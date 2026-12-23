# Cryptographic Timestamp Proof — paper_qmc_sign_problem_lower_bounds (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_qmc_sign_problem_lower_bounds (v2)`
- **Proof Package Generated:** `2026-12-23 12:20:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3e04d6ee01130dec23fd771bd7c6654204783225249496c12cd4176a61468ec6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 12:20:26 UTC** (signed by DigiCert, serial `0x2CC4F8309A70CBC8E1331466AAAA1190`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 12:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `qmc_sign_problem_lower_bounds_v2.pdf` | 982,065 | `b351bcc6783de52a665fae8362ee56cec6b30c0f3ee4ade28b08314f1b7cf299` |
| `qmc_sign_problem_lower_bounds_v2.tex` | 116,730 | `a0844887394226f60eb17717ebd839acabd93d0a5494788c762265ecb43944d7` |
| `qmc_sign_problem_lower_bounds_v2_source.zip` | 173,256 | `30011d66b0d7f8a4717e4045e1bc9022a45f8d2a93d00e08771b07a8db8bfd1b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3e04d6ee01130dec23fd771bd7c6654204783225249496c12cd4176a61468ec6`) at **`2026-12-23 12:20:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `qmc_sign_problem_lower_bounds_v2.pdf.tsr` certifies `qmc_sign_problem_lower_bounds_v2.pdf` (SHA-256 `b351bcc6783de52a665fae8362ee56cec6b30c0f3ee4ade28b08314f1b7cf299`) at **`2026-12-23 12:20:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3e04d6ee01130dec23fd771bd7c6654204783225249496c12cd4176a61468ec6`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `qmc_sign_problem_lower_bounds_v2.pdf.ots` certifies `qmc_sign_problem_lower_bounds_v2.pdf` (SHA-256 `b351bcc6783de52a665fae8362ee56cec6b30c0f3ee4ade28b08314f1b7cf299`) — **Pending Bitcoin confirmation — submitted 2026-12-23 12:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25563872
- **GitHub:** https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25563872`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_qmc_sign_problem_lower_bounds (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `qmc_sign_problem_lower_bounds_v2.pdf` and `qmc_sign_problem_lower_bounds_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
