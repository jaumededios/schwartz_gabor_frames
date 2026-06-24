# Comparator Setup

This repository has two active comparator targets:

- `Comparator/config_cz.json`
- `Comparator/config_schwartz.json`

The challenge modules import only Mathlib and restate the public theorem
surfaces. The solution modules keep the same theorem surfaces and bridge them to
the project-backed proofs.

The local comparator script runs both active configs:

```bash
./scripts/run_local_comparator.sh
```

If the comparator tools are not installed, run:

```bash
./scripts/setup_local_comparator_linux.sh
```

The setup script installs local copies under `.proof-audit-tools/`.
