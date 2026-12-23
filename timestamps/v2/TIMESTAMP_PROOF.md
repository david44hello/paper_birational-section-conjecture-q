# Cryptographic Timestamp Proof — paper_birational-section-conjecture-q (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_birational-section-conjecture-q (v2)`
- **Proof Package Generated:** `2026-12-23 09:07:19 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7d71483214bcf08f0bd8421825c90978766976aff266a612075cc40de15afa53`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 09:07:18 UTC** (signed by DigiCert, serial `0x5F1E17A70CE8244E8AAD7DEB0D44D6BF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 09:07 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `goel_birational_section_conjecture_q_v2_frozen.pdf` | 710,860 | `6e684f8e5c0556ad492dacbfc6a592d91b0f089758a94ae843bf91ff593f3412` |
| `goel_birational_section_conjecture_q_v2.tex` | 104,672 | `1eb75de6d51a7c7c0e2478e87e2932e5e0df3b0b95eb0c5be66ce063eb6462dc` |
| `goel_birational_section_conjecture_q_v2_source.zip` | 35,144 | `bf4f826af679d985d2b1289faa89c7566affd269224340bba04bc3636e3bd79c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7d71483214bcf08f0bd8421825c90978766976aff266a612075cc40de15afa53`) at **`2026-12-23 09:07:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `goel_birational_section_conjecture_q_v2_frozen.pdf.tsr` certifies `goel_birational_section_conjecture_q_v2_frozen.pdf` (SHA-256 `6e684f8e5c0556ad492dacbfc6a592d91b0f089758a94ae843bf91ff593f3412`) at **`2026-12-23 09:07:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7d71483214bcf08f0bd8421825c90978766976aff266a612075cc40de15afa53`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:07 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `goel_birational_section_conjecture_q_v2_frozen.pdf.ots` certifies `goel_birational_section_conjecture_q_v2_frozen.pdf` (SHA-256 `6e684f8e5c0556ad492dacbfc6a592d91b0f089758a94ae843bf91ff593f3412`) — **Pending Bitcoin confirmation — submitted 2026-12-23 09:07 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25558620
- **GitHub:** https://github.com/david44hello/paper_birational-section-conjecture-q/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25558620`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_birational-section-conjecture-q/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_birational-section-conjecture-q`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_birational-section-conjecture-q (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `goel_birational_section_conjecture_q_v2_frozen.pdf` and `goel_birational_section_conjecture_q_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
