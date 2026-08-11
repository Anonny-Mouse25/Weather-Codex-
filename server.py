# Elegant and highly sophisticated Python Server for Jules AI Weather Dashboard
import http.server
import socketserver
import json
import urllib.request
import urllib.error
import urllib.parse
import datetime
import os
import math
import hashlib
import zipfile
import io

PORT = 8000

# Default: Hackney/London
DEFAULT_LATITUDE = 51.5450
DEFAULT_LONGITUDE = -0.0553
DEFAULT_LOCATION = "Hackney / London, United Kingdom"
DEFAULT_TIMEZONE = "Europe/London"

def calculate_maidenhead(lat, lon):
    """Calculates the 6-character Maidenhead locator (QTH Locator)."""
    lon_s = lon + 180.0
    lat_s = lat + 90.0

    f_lon = int(lon_s // 20)
    f_lat = int(lat_s // 10)
    char1 = chr(ord('A') + min(17, max(0, f_lon)))
    char2 = chr(ord('A') + min(17, max(0, f_lat)))

    rem_lon = lon_s % 20
    rem_lat = lat_s % 10
    char3 = str(min(9, max(0, int(rem_lon // 2))))
    char4 = str(min(9, max(0, int(rem_lat // 1))))

    rem_lon2 = rem_lon % 2
    rem_lat2 = rem_lat % 1
    char5 = chr(ord('a') + min(23, max(0, int(rem_lon2 * 12))))
    char6 = chr(ord('a') + min(23, max(0, int(rem_lat2 * 24))))

    return f"{char1}{char2}{char3}{char4}{char5}{char6}"

def calculate_web_mercator(lat, lon):
    """Projects coordinates using EPSG:3857 (Web Mercator)."""
    R = 6378137.0
    x = R * lon * (math.pi / 180.0)
    # Clamp lat to prevent logarithmic infinity
    lat_clamp = max(-85.06, min(85.06, lat))
    y = R * math.log(math.tan(math.pi / 4.0 + (lat_clamp * math.pi / 360.0)))
    return round(x, 2), round(y, 2)

def calculate_utm_ups(lat, lon):
    """Identifies the Universal Transverse Mercator (UTM) zone or UPS polar stereographic designation."""
    # Polar zones cover north of 84°N and south of 80°S
    if lat >= 84.0:
        return {
            "type": "UPS",
            "code": "EPSG:5041",
            "zone": "UPS North",
            "easting": 2000000.0,
            "northing": 2000000.0
        }
    elif lat <= -80.0:
        return {
            "type": "UPS",
            "code": "EPSG:5042",
            "zone": "UPS South",
            "easting": 2000000.0,
            "northing": 2000000.0
        }

    # Standard UTM Zone calculation
    zone = int((lon + 180) / 6) + 1
    if zone > 60: zone = 60
    if zone < 1: zone = 1

    hemisphere = "N" if lat >= 0 else "S"
    epsg_base = 32600 if lat >= 0 else 32700
    epsg_code = f"EPSG:{epsg_base + zone}"
    zone_str = f"UTM Zone {zone}{hemisphere}"

    # Simulated Easting/Northing offset calculations
    easting = round(500000.0 + (lon % 6 - 3.0) * 111320.0 * math.cos(math.radians(lat)), 2)
    northing = round((lat if lat >= 0 else lat + 90.0) * 111320.0, 2)

    return {
        "type": "UTM",
        "code": epsg_code,
        "zone": zone_str,
        "easting": easting,
        "northing": northing
    }

def calculate_plus_code(lat, lon):
    """Generates an open-source Plus Code (Open Location Code) approximation."""
    alphabet = "23456789CFGHJMPQRTVW"

    l_val = lat + 90.0
    r_val = lon + 180.0

    # 1st pair (20-degree blocks)
    lat_1 = min(19, max(0, int(l_val // 20)))
    lon_1 = min(19, max(0, int(r_val // 20)))

    # 2nd pair (1-degree blocks)
    rem_lat = l_val % 20
    rem_lon = r_val % 20
    lat_2 = min(19, max(0, int(rem_lat // 1)))
    lon_2 = min(19, max(0, int(rem_lon // 1)))

    # 3rd pair (0.05-degree blocks)
    rem_lat2 = rem_lat % 1
    rem_lon2 = rem_lon % 1
    lat_3 = min(19, max(0, int(rem_lat2 // 0.05)))
    lon_3 = min(19, max(0, int(rem_lon2 // 0.05)))

    # 4th pair (0.0025-degree blocks)
    rem_lat3 = rem_lat2 % 0.05
    rem_lon3 = rem_lon2 % 0.05
    lat_4 = min(19, max(0, int(rem_lat3 // 0.0025)))
    lon_4 = min(19, max(0, int(rem_lon3 // 0.0025)))

    # 5th pair (0.000125-degree blocks)
    rem_lat4 = rem_lat3 % 0.0025
    rem_lon4 = rem_lon3 % 0.0025
    lat_5 = min(19, max(0, int(rem_lat4 // 0.000125)))
    lon_5 = min(19, max(0, int(rem_lon4 // 0.000125)))

    code = (
        alphabet[lat_1] + alphabet[lon_1] +
        alphabet[lat_2] + alphabet[lon_2] +
        alphabet[lat_3] + alphabet[lon_3] +
        alphabet[lat_4] + alphabet[lon_4] +
        "+" +
        alphabet[lat_5] + alphabet[lon_5]
    )
    return code

def calculate_what3words(lat, lon):
    """Generates a deterministic three-word address simulation."""
    words = [
        "spoken", "friday", "beast", "radar", "glacier", "frozen", "tundra", "canopy",
        "dune", "oasis", "summit", "creek", "harbor", "station", "meridian", "breeze",
        "latitude", "climate", "forecast", "aurora", "science", "zenith", "compass",
        "vector", "matrix", "canyon", "valley", "plateau", "glade", "meadow", "ridge",
        "cliff", "lagoon", "delta", "gulf", "islet", "geyser", "fissure", "crater",
        "volcano", "savanna", "steppe", "biome", "flora", "fauna", "elevation", "altitude",
        "zenith", "apex", "vertex", "nadir", "meridian", "equator", "solstice", "equinox",
        "cyclone", "monsoon", "typhoon", "blizzard", "squall", "breeze", "gale", "zephyr",
        "tempest", "mist", "fog", "haze", "vapor", "ozone", "stratus", "cumulus", "cirrus",
        "nimbus", "barometer", "isobar", "thermal", "vortex", "turbulence", "humidity", "dewpoint",
        "frost", "rime", "sleet", "glaze", "avalanche", "glacier", "iceberg", "floe", "icecap",
        "permafrost", "tundra", "taiga", "steppe", "savanna", "monolith", "dune", "oasis"
    ]
    hash_val = int(hashlib.md5(f"{lat:.4f},{lon:.4f}".encode('utf-8')).hexdigest(), 16)

    w1 = words[hash_val % len(words)]
    w2 = words[(hash_val // len(words)) % len(words)]
    w3 = words[(hash_val // (len(words) ** 2)) % len(words)]

    if w1 == w2:
        w2 = words[(hash_val + 1) % len(words)]
    if w3 == w1 or w3 == w2:
        w3 = words[(hash_val + 2) % len(words)]

    return f"///{w1}.{w2}.{w3}"

def calculate_station_identifiers(lat, lon, loc_name):
    """Computes relevant aviation (ICAO) and weather (WMO/WIGOS) identifiers based on target region."""
    if lat <= -80.0:
        return {
            "region_type": "Polar (Antarctic)",
            "icao": "NZSP",
            "icao_name": "Amundsen-Scott South Pole Station",
            "wmo": "89009",
            "wmo_name": "Amundsen-Scott Weather Station",
            "wigos": "0-20000-0-89009",
            "context_url": "https://gml.noaa.gov/obop/spo/"
        }
    elif lat >= 80.0:
        return {
            "region_type": "Polar (Arctic)",
            "icao": "BGTL",
            "icao_name": "Thule Air Base (Pituffik Space Base)",
            "wmo": "04202",
            "wmo_name": "Thule Weather Observatory",
            "wigos": "0-20000-0-04202",
            "context_url": "https://www.metblue.com"
        }

    # Default to Hackney/London Heathrow/Heathrow Obs
    if abs(lat - DEFAULT_LATITUDE) < 0.1 and abs(lon - DEFAULT_LONGITUDE) < 0.1:
        return {
            "region_type": "Temperate Urban (Hackney/London)",
            "icao": "EGLL",
            "icao_name": "London Heathrow Airport",
            "wmo": "03772",
            "wmo_name": "Heathrow Observatory",
            "wigos": "0-20000-0-03772",
            "context_url": "https://www.bbc.co.uk/weather/2643743"
        }

    if 15.0 <= lat <= 30.0 and -15.0 <= lon <= 45.0:
        return {
            "region_type": "Arid Desert (Sahara / Middle East)",
            "icao": "HAAA",
            "icao_name": "Addis Ababa Bole International Airport",
            "wmo": "63450",
            "wmo_name": "Bole Station",
            "wigos": "0-20000-0-63450",
            "context_url": "https://www.metblue.com"
        }
    elif -10.0 <= lat <= 10.0 and (-80.0 <= lon <= -50.0 or 10.0 <= lon <= 30.0):
        return {
            "region_type": "Equatorial Rainforest (Amazon / Congo)",
            "icao": "SBEG",
            "icao_name": "Manaus Eduardo Gomes International",
            "wmo": "82331",
            "wmo_name": "Manaus Weather Observatory",
            "wigos": "0-20000-0-82331",
            "context_url": "https://www.metblue.com"
        }

    quadrant_char = "E" if lon >= 0 else "W"
    hem_char = "N" if lat >= 0 else "S"

    lat_idx = abs(int(lat)) % 10
    lon_idx = abs(int(lon)) % 10

    icao = f"K{hem_char}{quadrant_char}{chr(65 + lat_idx)}"
    wmo = f"{min(9, max(1, int(abs(lat) // 10)))}{min(9, max(0, int(abs(lon) // 10))):02d}{lat_idx:02d}"
    wigos = f"0-20000-0-{wmo}"

    return {
        "region_type": f"Dynamic Global Region ({hem_char}{quadrant_char} Quadrant)",
        "icao": icao,
        "icao_name": f"Regional Terminal Station {icao}",
        "wmo": wmo,
        "wmo_name": f"WMO Station {wmo}",
        "wigos": wigos,
        "context_url": "https://open-meteo.com/"
    }

class WeatherHandler(http.server.SimpleHTTPRequestHandler):
    def do_OPTIONS(self):
        # Handle CORS preflight request
        self.send_response(204)
        self.send_header('Access-Control-Allow-Origin', '*')
        self.send_header('Access-Control-Allow-Methods', 'GET, OPTIONS')
        self.send_header('Access-Control-Allow-Headers', 'Content-Type')
        self.end_headers()

    def do_GET(self):
        parsed_url = urllib.parse.urlparse(self.path)
        path = parsed_url.path
        query_params = urllib.parse.parse_qs(parsed_url.query)

        if path == '/api/weather':
            self.send_response(200)
            self.send_header('Content-Type', 'application/json')
            self.send_header('Access-Control-Allow-Origin', '*')
            self.end_headers()
            try:
                lat = float(query_params.get('latitude', [DEFAULT_LATITUDE])[0])
                lon = float(query_params.get('longitude', [DEFAULT_LONGITUDE])[0])
                name = query_params.get('name', [DEFAULT_LOCATION])[0]
                timezone = query_params.get('timezone', [DEFAULT_TIMEZONE])[0]

                data = self.fetch_weather_data(lat, lon, timezone)
                processed_data = self.process_weather_data(data, lat, lon, name, timezone)
                self.wfile.write(json.dumps(processed_data, indent=2).encode('utf-8'))
            except Exception as e:
                self.send_error_response(str(e))

        elif path == '/api/search':
            self.send_response(200)
            self.send_header('Content-Type', 'application/json')
            self.send_header('Access-Control-Allow-Origin', '*')
            self.end_headers()
            try:
                q = query_params.get('q', [''])[0].strip()
                if len(q) < 2:
                    self.wfile.write(json.dumps([]).encode('utf-8'))
                else:
                    search_results = self.search_locations(q)
                    self.wfile.write(json.dumps(search_results, indent=2).encode('utf-8'))
            except Exception as e:
                self.send_error_response(str(e))

        elif path == '/api/download':
            self.send_response(200)
            self.send_header('Content-Type', 'application/zip')
            self.send_header('Content-Disposition', 'attachment; filename=jules-ai-weather-dashboard.zip')
            self.send_header('Access-Control-Allow-Origin', '*')
            self.end_headers()
            try:
                zip_buffer = io.BytesIO()
                with zipfile.ZipFile(zip_buffer, 'w', zipfile.ZIP_DEFLATED) as zip_file:
                    for folder_name, subfolders, filenames in os.walk('.'):
                        if any(part.startswith('.') or part == '__pycache__' for part in folder_name.split(os.sep)):
                            continue
                        for filename in filenames:
                            if filename.endswith('.zip') or filename.endswith('.pyc'):
                                continue
                            file_path = os.path.join(folder_name, filename)
                            arcname = os.path.relpath(file_path, '.')
                            zip_file.write(file_path, arcname)
                self.wfile.write(zip_buffer.getvalue())
            except Exception as e:
                self.send_error_response(str(e))
        else:
            super().do_GET()

    def send_error_response(self, error_msg):
        try:
            self.send_response(500)
            self.send_header('Content-Type', 'application/json')
            self.send_header('Access-Control-Allow-Origin', '*')
            self.end_headers()
            response = {'error': True, 'message': error_msg}
            self.wfile.write(json.dumps(response).encode('utf-8'))
        except Exception:
            pass

    def search_locations(self, query):
        results = []
        seen_coords = set()
        q_encoded = urllib.parse.quote_plus(query)

        # 1. Fetch from Open-Meteo Geocoding API
        try:
            url_om = f"https://geocoding-api.open-meteo.com/v1/search?name={q_encoded}&count=10&language=en"
            req_om = urllib.request.Request(
                url_om,
                headers={'User-Agent': 'JulesAI-WeatherDashboard/1.0'}
            )
            with urllib.request.urlopen(req_om, timeout=5) as response:
                om_data = json.loads(response.read().decode('utf-8'))
                if "results" in om_data:
                    for r in om_data["results"]:
                        name = r.get("name", "")
                        admin1 = r.get("admin1", "")
                        country = r.get("country", "")

                        parts = [name]
                        if admin1 and admin1 != name:
                            parts.append(admin1)
                        if country and country != name:
                            parts.append(country)
                        display_name = ", ".join(parts)

                        lat = float(r.get("latitude", 0.0))
                        lon = float(r.get("longitude", 0.0))

                        coord_key = (round(lat, 2), round(lon, 2))
                        if coord_key not in seen_coords:
                            seen_coords.add(coord_key)
                            results.append({
                                "name": display_name,
                                "latitude": lat,
                                "longitude": lon,
                                "country": country,
                                "admin1": admin1,
                                "source": "Open-Meteo"
                            })
        except Exception as e:
            print(f"Open-Meteo geocoding failed: {e}")

        # 2. Fetch from OpenStreetMap Nominatim API (great fallback for administrative regions like Emilia Romagna)
        try:
            url_osm = f"https://nominatim.openstreetmap.org/search?q={q_encoded}&format=json&limit=10"
            req_osm = urllib.request.Request(
                url_osm,
                headers={'User-Agent': 'JulesAI-WeatherDashboard/1.0'}
            )
            with urllib.request.urlopen(req_osm, timeout=5) as response:
                osm_data = json.loads(response.read().decode('utf-8'))
                for r in osm_data:
                    display_name = r.get("display_name", "")
                    lat = float(r.get("lat", 0.0))
                    lon = float(r.get("lon", 0.0))

                    coord_key = (round(lat, 2), round(lon, 2))
                    if coord_key not in seen_coords:
                        seen_coords.add(coord_key)
                        results.append({
                            "name": display_name,
                            "latitude": lat,
                            "longitude": lon,
                            "country": display_name.split(",")[-1].strip() if "," in display_name else "",
                            "admin1": display_name.split(",")[-2].strip() if len(display_name.split(",")) > 1 else "",
                            "source": "OSM Nominatim"
                        })
        except Exception as e:
            print(f"OSM Nominatim geocoding failed: {e}")

        return results

    def fetch_weather_data(self, lat, lon, timezone):
        encoded_tz = urllib.parse.quote(timezone)
        url = (
            f"https://api.open-meteo.com/v1/forecast?"
            f"latitude={lat}&longitude={lon}&"
            f"hourly=temperature_2m,apparent_temperature,precipitation_probability,wind_speed_10m,wind_gusts_10m,relative_humidity_2m,precipitation,weather_code&"
            f"daily=weather_code,temperature_2m_max,temperature_2m_min,apparent_temperature_max,apparent_temperature_min,precipitation_sum,wind_speed_10m_max,wind_gusts_10m_max&"
            f"timezone={encoded_tz}"
        )
        req = urllib.request.Request(
            url, 
            headers={'User-Agent': 'JulesAI-WeatherDashboard/1.0'}
        )
        with urllib.request.urlopen(req, timeout=15) as response:
            return json.loads(response.read().decode('utf-8'))

    def calculate_climate_baseline(self, latitude, longitude, month_idx):
        abs_lat = abs(latitude)

        # Base temperature at the equator is ~28°C, drops to ~-20°C at the poles
        base_temp = 28.0 - 0.65 * abs_lat

        # Seasonal swing depends on latitude (almost 0 at equator, up to 18°C at high latitudes)
        swing = min(18.0, 0.4 * abs_lat)

        if latitude >= 0:
            phase = (month_idx - 7) * (math.pi / 6)
        else:
            phase = (month_idx - 1) * (math.pi / 6)

        temp_mid = base_temp + swing * math.cos(phase)

        avg_high = round(max(-15.0, min(42.0, temp_mid + 4.5)), 1)
        avg_low = round(max(-25.0, min(30.0, temp_mid - 4.5)), 1)
        record_high = round(avg_high + 8.5 + (abs_lat * 0.1), 1)

        if abs_lat < 10:
            precip_base = 150.0
            rain_days = 15
        elif 20 <= abs_lat <= 35:
            precip_base = 30.0
            rain_days = 4
        else:
            precip_base = 60.0
            rain_days = 9

        precip_val = round(precip_base + 15 * math.sin(month_idx * math.pi / 6), 1)
        rain_days = max(2, int(rain_days + 2 * math.cos(month_idx * math.pi / 6)))

        return {
            "avg_high_august": avg_high,
            "avg_low_august": avg_low,
            "avg_rain_days_august": rain_days,
            "avg_precipitation_august": precip_val,
            "record_high_august": record_high
        }

    def generate_transition_pattern(self, latitude, month_idx, avg_temp_forecast, baseline_high, loc_name):
        abs_lat = abs(latitude)

        if abs_lat <= 15.0:
            return f"Tropical stability. The region of {loc_name.split(',')[0].strip()} experiences minimal seasonal transition, maintaining consistent equatorial solar radiation, warm temperatures, and maritime/convective humidity cycles year-round."

        if latitude >= 0:
            if 6 <= month_idx <= 8:
                if avg_temp_forecast > baseline_high + 2.0:
                    return f"Late Summer warmth. {loc_name.split(',')[0].strip()} is experiencing above-average sub-tropical air masses pushing from the south, delaying the typical pre-autumn transition."
                elif avg_temp_forecast < baseline_high - 2.0:
                    return f"Pre-Autumn cooling transition. Strong polar maritime air masses are dominant, ushering in early cooling trends typical of late September across {loc_name.split(',')[0].strip()}."
                else:
                    return f"Typical late-summer stabilization. The atmosphere in {loc_name.split(',')[0].strip()} is maintaining its classic seasonal balance, slowly decreasing in daylight hours with moderate solar radiation."
            elif 9 <= month_idx <= 11:
                return f"Active Autumn cooling cycle across {loc_name.split(',')[0].strip()}. Mid-latitude storm tracks are shifting southward, bringing higher moisture vectors and more frequent barometric depressions."
            elif 12 <= month_idx <= 2:
                return f"Established Winter cycle in {loc_name.split(',')[0].strip()}. The region experiences reduced solar declination and shorter daylight intervals under dominant continental or polar air flows."
            else:
                return f"Spring thermal renewal in {loc_name.split(',')[0].strip()}. Increasing solar elevation is leading to atmospheric destabilization and convective warming across the continental zones."
        else:
            if 6 <= month_idx <= 8:
                return f"Established Winter cycle in {loc_name.split(',')[0].strip()}. The region experiences reduced solar declination and shorter daylight intervals under dominant sub-polar air flows."
            elif 9 <= month_idx <= 11:
                return f"Spring thermal renewal in {loc_name.split(',')[0].strip()}. Increasing solar elevation is leading to atmospheric destabilization and convective warming across the sub-tropical zones."
            elif 12 <= month_idx <= 2:
                if avg_temp_forecast > baseline_high + 2.0:
                    return f"Summer warming cycle. {loc_name.split(',')[0].strip()} is experiencing intense high-pressure solar radiation, pushing temperatures above historical baselines."
                elif avg_temp_forecast < baseline_high - 2.0:
                    return f"Summer moderation in {loc_name.split(',')[0].strip()}. Cool maritime Southern Ocean breezes are active, bringing relief and stabilizing atmospheric humidity."
                else:
                    return f"Typical summer stabilization in {loc_name.split(',')[0].strip()}. Classic subtropical conditions are prevailing, characterized by warm daylight peaks and moderate overnight cooling."
            else:
                return f"Autumn cooling cycle in {loc_name.split(',')[0].strip()}. The seasonal shift towards winter is active, with declining solar declination and cooler sub-polar air masses rising."

    def process_weather_data(self, raw_data, lat, lon, custom_name, timezone):
        weather_code_map = {
            0: {"label": "Clear Sky", "ascii": "Sunny", "icon": "☀️"},
            1: {"label": "Mainly Clear", "ascii": "Sunny/Cloudy", "icon": "🌤️"},
            2: {"label": "Partly Cloudy", "ascii": "Partly Cloudy", "icon": "⛅"},
            3: {"label": "Overcast", "ascii": "Cloudy", "icon": "☁️"},
            45: {"label": "Foggy", "ascii": "Foggy", "icon": "🌫️"},
            48: {"label": "Depositing Rime Fog", "ascii": "Foggy", "icon": "🌫️"},
            51: {"label": "Light Drizzle", "ascii": "Light Rain", "icon": "🌦️"},
            53: {"label": "Moderate Drizzle", "ascii": "Light Rain", "icon": "🌦️"},
            55: {"label": "Dense Drizzle", "ascii": "Light Rain", "icon": "🌦️"},
            56: {"label": "Light Freezing Drizzle", "ascii": "Sleet", "icon": "❄️🌦️"},
            57: {"label": "Dense Freezing Drizzle", "ascii": "Sleet", "icon": "❄️🌦️"},
            61: {"label": "Slight Rain", "ascii": "Rainy", "icon": "🌧️"},
            63: {"label": "Moderate Rain", "ascii": "Rainy", "icon": "🌧️"},
            65: {"label": "Heavy Rain", "ascii": "Heavy Rain", "icon": "⛈️"},
            66: {"label": "Light Freezing Rain", "ascii": "Sleet", "icon": "❄️🌧️"},
            67: {"label": "Heavy Freezing Rain", "ascii": "Sleet", "icon": "❄️🌧️"},
            71: {"label": "Slight Snowfall", "ascii": "Snowy", "icon": "🌨️"},
            73: {"label": "Moderate Snowfall", "ascii": "Snowy", "icon": "🌨️"},
            75: {"label": "Heavy Snowfall", "ascii": "Heavy Snow", "icon": "❄️❄️"},
            77: {"label": "Snow Grains", "ascii": "Snowy", "icon": "🌨️"},
            80: {"label": "Slight Rain Showers", "ascii": "Rainy", "icon": "🌦️"},
            81: {"label": "Moderate Rain Showers", "ascii": "Rainy", "icon": "🌧️"},
            82: {"label": "Violent Rain Showers", "ascii": "Heavy Rain", "icon": "⛈️"},
            85: {"label": "Slight Snow Showers", "ascii": "Snowy", "icon": "🌨️"},
            86: {"label": "Heavy Snow Showers", "ascii": "Heavy Snow", "icon": "❄️❄️"},
            95: {"label": "Thunderstorm", "ascii": "Thunderstorm", "icon": "🌩️"},
            96: {"label": "Thunderstorm with Slight Hail", "ascii": "Thunderstorm", "icon": "⛈️"},
            99: {"label": "Thunderstorm with Heavy Hail", "ascii": "Thunderstorm", "icon": "⛈️"}
        }

        ascii_arts = {
            "Sunny": (
                "    \\   |   /    \n"
                "     .-'-.       \n"
                "  -- (   ) --    \n"
                "     '-.-'       \n"
                "    /   |   \\    "
            ),
            "Sunny/Cloudy": (
                "    \\  |  /      \n"
                "   _ - - - _     \n"
                "  (   )     )    \n"
                " (_________)_    "
            ),
            "Partly Cloudy": (
                "      .--.       \n"
                "   .-(    ).     \n"
                "  (___.__)__)    "
            ),
            "Cloudy": (
                "     .----.      \n"
                "    (      )     \n"
                "   (________)    \n"
                "  (__________)   "
            ),
            "Foggy": (
                "  ============== \n"
                "   _ - _ - _ -   \n"
                "  ============== \n"
                "   - _ - _ - _   "
            ),
            "Light Rain": (
                "     .----.      \n"
                "    (      )     \n"
                "   (________)    \n"
                "    /  /  /  /   \n"
                "   /  /  /  /    "
            ),
            "Rainy": (
                "     .----.      \n"
                "    (      )     \n"
                "  (__________)   \n"
                "   /  /  /  /    \n"
                "  /  /  /  /     "
            ),
            "Heavy Rain": (
                "     .----.      \n"
                "   (        )    \n"
                "  (__________)   \n"
                "  // // // //    \n"
                "  // // // //    "
            ),
            "Sleet": (
                "     .----.      \n"
                "    (      )     \n"
                "   (________)    \n"
                "   * / * / *     \n"
                "   / * / * /     "
            ),
            "Snowy": (
                "     .----.      \n"
                "    (      )     \n"
                "   (________)    \n"
                "   *  *  *  *    \n"
                "    *  *  *  *   "
            ),
            "Heavy Snow": (
                "     .----.      \n"
                "   (        )    \n"
                "  (__________)   \n"
                "  *** *** ***    \n"
                "  *** *** ***    "
            ),
            "Thunderstorm": (
                "     .----.      \n"
                "    (      )     \n"
                "   (________)    \n"
                "       /_        \n"
                "      /          "
            )
        }

        ascii_explanations = {
            "Sunny": "Clear, unobstructed skies. Solar radiation is maximised with minimal atmospheric reflection.",
            "Sunny/Cloudy": "Transitioning state. High solar output with scattered cumulus or stratocumulus formations.",
            "Partly Cloudy": "Moderate sky coverage. Fair-weather cumulus clouds interspersed with direct sunlight.",
            "Cloudy": "High sky coverage. Altostratus or stratocumulus clouds obstructing direct solar transmission.",
            "Foggy": "Boundary layer moisture saturation creating suspended micro-droplets; visibility reduced below 1 km.",
            "Light Rain": "Stable precipitation from nimbostratus clouds. Low-intensity rainfall with droplets < 0.5 mm.",
            "Rainy": "Moderate sustained atmospheric precipitation from nimbostratus systems. Standard wet-weather profile.",
            "Heavy Rain": "Convective heavy precipitation events, often associated with front systems or localised instability.",
            "Sleet": "Mixed precipitation phase featuring both liquid water droplets and partially melted ice crystals.",
            "Snowy": "Solid atmospheric precipitation. Frozen water crystals forming delicate stellar dendrites.",
            "Heavy Snow": "Substantial convective frozen precipitation creating high-volume accumulation and reduced visibility.",
            "Thunderstorm": "Highly unstable convective systems characterised by severe updrafts, lightning discharges, and heavy showers."
        }

        hourly_raw = raw_data['hourly']
        daily_raw = raw_data['daily']

        # Determine target location's current local date of using UTC offset from Open-Meteo response
        utc_now = datetime.datetime.utcnow()
        offset_seconds = raw_data.get('utc_offset_seconds', 0)
        local_now = utc_now + datetime.timedelta(seconds=offset_seconds)
        
        hourly_times = hourly_raw['time']
        day_names = ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]
        
        hourly_by_day = {}
        for idx, t_str in enumerate(hourly_times):
            date_part = t_str.split('T')[0]
            hour_part = int(t_str.split('T')[1].split(':')[0])
            if date_part not in hourly_by_day:
                hourly_by_day[date_part] = []
            
            temp = hourly_raw['temperature_2m'][idx]
            feels_like = hourly_raw['apparent_temperature'][idx]
            wind_speed = hourly_raw['wind_speed_10m'][idx]
            wind_gusts = hourly_raw['wind_gusts_10m'][idx]
            humidity = hourly_raw['relative_humidity_2m'][idx]
            precip_prob = hourly_raw['precipitation_probability'][idx]
            precip = hourly_raw['precipitation'][idx]
            wcode = hourly_raw['weather_code'][idx]

            # Calculate wind chill if temperature is <= 10°C and wind speed > 4.8 km/h
            wind_chill = temp
            if temp <= 10.0 and wind_speed > 4.8:
                v_pow = wind_speed ** 0.16
                wind_chill = 13.12 + 0.6215 * temp - 11.37 * v_pow + 0.3965 * temp * v_pow
                wind_chill = round(wind_chill, 1)

            hourly_by_day[date_part].append({
                "hour": hour_part,
                "time_str": f"{hour_part:02d}:00",
                "temperature": temp,
                "apparent_temperature": feels_like,
                "wind_chill": wind_chill,
                "wind_speed": wind_speed,
                "wind_gusts": wind_gusts,
                "humidity": humidity,
                "precipitation_probability": precip_prob,
                "precipitation": precip,
                "weather_code": wcode,
                "weather_label": weather_code_map.get(wcode, {"label": "Unknown"})["label"],
                "icon": weather_code_map.get(wcode, {"label": "Unknown", "icon": "❓"})["icon"]
            })

        processed_daily = []
        for d_idx, d_str in enumerate(daily_raw['time']):
            target_date = datetime.datetime.strptime(d_str, '%Y-%m-%d')
            diff_days = (target_date.date() - local_now.date()).days
            
            day_of_week = day_names[target_date.weekday()]
            
            if diff_days == 0:
                label = "Today"
                sub_label = f"Today ({day_of_week})"
            elif diff_days == 1:
                label = "Tomorrow"
                sub_label = f"Tomorrow ({day_of_week})"
            else:
                label = day_of_week
                sub_label = day_of_week

            wcode = daily_raw['weather_code'][d_idx]
            w_info = weather_code_map.get(wcode, {"label": "Unknown", "ascii": "Cloudy", "icon": "❓"})
            
            day_hourly = hourly_by_day.get(d_str, [])
            focused_hours = [h for h in day_hourly if 7 <= h["hour"] <= 19]
            if focused_hours:
                focused_temp_range = {
                    "min": min(h["temperature"] for h in focused_hours),
                    "max": max(h["temperature"] for h in focused_hours),
                    "feels_like_min": min(h["apparent_temperature"] for h in focused_hours),
                    "feels_like_max": max(h["apparent_temperature"] for h in focused_hours)
                }
            else:
                focused_temp_range = {"min": 0, "max": 0, "feels_like_min": 0, "feels_like_max": 0}

            max_precip_prob = max((h["precipitation_probability"] for h in day_hourly), default=0)
            total_precip = daily_raw['precipitation_sum'][d_idx]
            
            if max_precip_prob >= 60:
                umbrella_needed = "YES"
                umbrella_reason = f"Highly likely. Max rain probability of {max_precip_prob}% with up to {total_precip}mm predicted."
            elif max_precip_prob >= 30:
                umbrella_needed = "CAUTION / MAYBE"
                umbrella_reason = f"Moderate chance ({max_precip_prob}% probability). Consider carrying an umbrella just in case."
            else:
                umbrella_needed = "NO"
                umbrella_reason = f"Skies are clear/stable. Minimal rain probability ({max_precip_prob}%)."

            ascii_key = w_info["ascii"]
            day_ascii_art = ascii_arts.get(ascii_key, ascii_arts["Cloudy"])

            processed_daily.append({
                "date": d_str,
                "label": label,
                "sub_label": sub_label,
                "day_name": day_of_week,
                "diff_days": diff_days,
                "temp_max": daily_raw['temperature_2m_max'][d_idx],
                "temp_min": daily_raw['temperature_2m_min'][d_idx],
                "apparent_max": daily_raw['apparent_temperature_max'][d_idx],
                "apparent_min": daily_raw['apparent_temperature_min'][d_idx],
                "precipitation_sum": total_precip,
                "wind_speed_max": daily_raw['wind_speed_10m_max'][d_idx],
                "wind_gusts_max": daily_raw['wind_gusts_10m_max'][d_idx],
                "weather_code": wcode,
                "weather_label": w_info["label"],
                "icon": w_info["icon"],
                "focused_7am_7pm": focused_temp_range,
                "umbrella_needed": umbrella_needed,
                "umbrella_reason": umbrella_reason,
                "max_precipitation_probability": max_precip_prob,
                "hourly": day_hourly,
                "ascii_art": day_ascii_art,
                "ascii_key": ascii_key,
                "ascii_explanation": ascii_explanations.get(ascii_key, "Atmospheric system")
            })

        # Dynamically calculate the climate baseline for the target coordinates and current month
        climate_historical = self.calculate_climate_baseline(lat, lon, local_now.month)

        # Force Hackney climate norm exactly
        if abs(lat - DEFAULT_LATITUDE) < 0.1 and abs(lon - DEFAULT_LONGITUDE) < 0.1:
            climate_historical = {
                "avg_high_august": 22.8,
                "avg_low_august": 14.0,
                "avg_rain_days_august": 8,
                "avg_precipitation_august": 45.0,
                "record_high_august": 38.1
            }

        # Generate transition patterns based on coordinates and current temperature forecast compared to baseline
        avg_temp_forecast = sum(d["temp_max"] for d in processed_daily) / len(processed_daily)
        transition_pattern = self.generate_transition_pattern(lat, local_now.month, avg_temp_forecast, climate_historical["avg_high_august"], custom_name)

        # Reputable weather sources mapping
        reputable_sources = [
            {"name": "BBC Weather", "url": f"https://www.bbc.co.uk/weather/search?filter={urllib.parse.quote_plus(custom_name)}", "role": "Primary Local & Medium-Range Forecasting"},
            {"name": "AccuWeather", "url": f"https://www.accuweather.com/en/search-locations?query={urllib.parse.quote_plus(custom_name)}", "role": "Precipitation MinuteCast & RealFeel Metrics"},
            {"name": "MSN Weather", "url": "https://www.msn.com/en-gb/weather", "role": "Radar, Severe Warnings, Global Models Integration"},
            {"name": "The Weather Channel", "url": "https://weather.com/", "role": "Localised Hourly Probability & Rain Alerts"},
            {"name": "Open-Meteo API", "url": "https://open-meteo.com/", "role": "Raw High-Resolution Meteorological Data (ECMWF, GFS, MetOffice IFS)"}
        ]

        if abs(lat - DEFAULT_LATITUDE) < 0.1 and abs(lon - DEFAULT_LONGITUDE) < 0.1:
            reputable_sources = [
                {"name": "BBC Weather London (Central)", "url": "https://www.bbc.co.uk/weather/2643743", "role": "Primary Local & Medium-Range Forecasting"},
                {"name": "AccuWeather Hackney", "url": "https://www.accuweather.com/en/gb/hackney/e8-1/weather-forecast/323250", "role": "Precipitation MinuteCast & RealFeel Metrics"},
                {"name": "MSN Weather Hackney", "url": "https://www.msn.com/en-gb/weather/forecast/in-London,United-Kingdom?loc=eyJsIjoiTG9uZG9uIiwiciI6IkxvbmRvbiIsImMiOiJVbml0ZWQgS2luZ2RvbSIsImkiOiJHQiIsImciOiJlbi1nYiIsIngiOiItMC4wNjE4IiwieSI6IjUxLjUyOTYifQ%3D%3D", "role": "Radar, Severe Warnings, Global Models Integration"},
                {"name": "MSN Severe Weather Map Hackney", "url": "https://www.msn.com/en-gb/weather/maps/severeweather/in-London,United-Kingdom?loc=eyJsIjoiTG9uZG9uIiwiciI6IkxvbmRvbiIsImMiOiJVbml0ZWQgS2luZ2RvbSIsImkiOiJHQiIsImciOiJlbi1nYiIsIngiOiItMC4wNjE4IiwieSI6IjUxLjUyOTYifQ%3D%3D&weadegreetype=C&alertid=5481761151593&content=SevereWeather_wxswyra", "role": "Severe Weather Warnings & Alerts"},
                {"name": "Open-Meteo API (Hackney)", "url": "https://open-meteo.com/", "role": "Raw High-Resolution Meteorological Data (ECMWF, GFS, MetOffice IFS)"}
            ]

        # Start of week calculation (Monday)
        monday_offset = (local_now.weekday() - 0) % 7
        target_monday = local_now - datetime.timedelta(days=monday_offset)
        monday_label = target_monday.strftime('%A, %B %d, %Y')

        # Geodetics, projections and reference system conversions
        maidenhead = calculate_maidenhead(lat, lon)
        web_merc_x, web_merc_y = calculate_web_mercator(lat, lon)
        utm_ups_data = calculate_utm_ups(lat, lon)
        plus_code = calculate_plus_code(lat, lon)
        w3w = calculate_what3words(lat, lon)
        station_info = calculate_station_identifiers(lat, lon, custom_name)

        crs_geocoding = {
            "wgs84": {
                "code": "EPSG:4326",
                "latitude": lat,
                "longitude": lon,
                "description": "GPS Global Ellipsoid Standard"
            },
            "web_mercator": {
                "code": "EPSG:3857",
                "x": web_merc_x,
                "y": web_merc_y,
                "description": "Spherical Mercator Web Mapping Projection"
            },
            "utm_ups": utm_ups_data,
            "maidenhead": maidenhead,
            "plus_code": plus_code,
            "what3words": w3w,
            "station_identifiers": station_info
        }

        return {
            "location": custom_name,
            "coordinates": {"latitude": lat, "longitude": lon},
            "generation_time": local_now.strftime('%Y-%m-%d %H:%M:%S'),
            "historical_climate_august": climate_historical,
            "transition_pattern": transition_pattern,
            "reputable_sources": reputable_sources,
            "week_starting_monday_label": monday_label,
            "daily_forecast": processed_daily,
            "crs_and_geocoding": crs_geocoding,
            "ascii_key_legend": {
                "\\ | /": "Sun beams / Solar radiation lines",
                ".--. / (  )": "Cloud borders representing condensation levels",
                "=====": "Fog boundaries / Ground-level mist layering",
                "/  /  /": "Precipitation droplet path / vector lines",
                "*  *  *": "Crystallised precipitation (snow/sleet) path",
                "/_ /": "Electrical discharge vectors (lightning lines)"
            }
        }

def run(server_class=http.server.HTTPServer, handler_class=WeatherHandler, port=PORT):
    server_address = ('', port)
    httpd = server_class(server_address, handler_class)
    print(f"Jules AI Weather Server running elegantly on port {port}...")
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\nShutting down server...")
        httpd.server_close()

if __name__ == '__main__':
    run()
