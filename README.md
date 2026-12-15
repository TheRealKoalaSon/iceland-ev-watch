# Iceland AWD Electric SUV Daily Watch

Tracks live Icelandic car listings for **pure electric, AWD mid-size SUVs** (max 24 months old, under 50,000 km) sorted by:
1. **Budget tier:** Primary target **≤ 6.0M ISK** on top, Tentative **6.0M – 8.5M ISK** underneath
2. **Personal priority:** `#1 Kia EV5` → `#2 Hyundai Ioniq 5` → `#3 VW ID.4` → Untested models

Publishes a responsive mobile-first interactive web dashboard (`docs/index.html`) on **GitHub Pages** (zero file downloads; tap any car photo or title to jump straight to the listing) and sends a clean daily morning push notification via `ntfy.sh`.

## Security Design
- **Strict domain allowlist:** Every car link is validated in code to allow only `https://` links on `allirbilar.is`, `notadir.is`, `auto.is`, and `veldurafbil.is`.
- **Encrypted `ntfy` secret:** Never put your private `ntfy` topic name into `config.json` in a public repository — store it in **GitHub Repository Settings → Secrets and variables → Actions → `NTFY_TOPIC`**.

## Quick GitHub Pages + Actions Setup (2 minutes)

1. Create a new GitHub repository (e.g. `iceland-ev-watch`) with **2FA enabled** on your GitHub account.
2. Upload the project files (making sure `"topic": ""` in `config.json` so your private topic stays secret).
3. Add your secret phone topic:
   - Go to **Settings → Secrets and variables → Actions → New repository secret**
   - Name: `NTFY_TOPIC`
   - Value: your long private topic string (subscribe to that exact topic in the **ntfy** app on your phone)
4. Enable GitHub Pages:
   - Go to **Settings → Pages → Build and deployment**
   - Source: **Deploy from a branch** → Branch: `main` → Folder: `/docs` → **Save**
5. Run once manually to verify:
   - Go to **Actions → Daily Iceland AWD EV Watch → Run workflow**
   - After ~20 seconds, your phone will receive the clean push notification and tapping it opens `https://<your-username>.github.io/iceland-ev-watch/` directly in Safari/Chrome!
   - On your phone, tap **Share → Add to Home Screen** to pin it like an app.
