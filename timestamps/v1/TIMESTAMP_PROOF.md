# Cryptographic Timestamp Proof — paper_qmc_sign_problem_lower_bounds (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_qmc_sign_problem_lower_bounds (v1)`
- **Proof Package Generated:** `2026-12-21 20:39:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a22b83ae8b42e5a3833bb0456273bef9ce240acea8ccc4f07d76a49973f9da33`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-21 20:39:11 UTC** (signed by DigiCert, serial `0xB002B222672FD46C4A9D2FAF77768ECF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-21 20:39 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `qmc_sign_problem_lower_bounds_v1.pdf` | 967,987 | `e999d73b392576bcac7da010bbe7a64b382237f52f9b40941531d4e91ab80c81` |
| `qmc_sign_problem_lower_bounds_v1.tex` | 102,526 | `eb88550dbd44f763778f05c9ffb7a98cf1518fa84e8aac0b295c953841123cfc` |
| `qmc_sign_problem_lower_bounds_v1_source.zip` | 178,872 | `ef4903462ca7feb5268c37c2babbc44e8dbe9b01b9de7be18390bffae2655185` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a22b83ae8b42e5a3833bb0456273bef9ce240acea8ccc4f07d76a49973f9da33`) at **`2026-12-21 20:39:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `qmc_sign_problem_lower_bounds_v1.pdf.tsr` certifies `qmc_sign_problem_lower_bounds_v1.pdf` (SHA-256 `e999d73b392576bcac7da010bbe7a64b382237f52f9b40941531d4e91ab80c81`) at **`2026-12-21 20:39:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a22b83ae8b42e5a3833bb0456273bef9ce240acea8ccc4f07d76a49973f9da33`) — **Pending Bitcoin confirmation — submitted 2026-12-21 20:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `qmc_sign_problem_lower_bounds_v1.pdf.ots` certifies `qmc_sign_problem_lower_bounds_v1.pdf` (SHA-256 `e999d73b392576bcac7da010bbe7a64b382237f52f9b40941531d4e91ab80c81`) — **Pending Bitcoin confirmation — submitted 2026-12-21 20:39 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25504226
- **GitHub:** https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25504226`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_qmc_sign_problem_lower_bounds`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_qmc_sign_problem_lower_bounds (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `qmc_sign_problem_lower_bounds_v1.pdf` and `qmc_sign_problem_lower_bounds_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
