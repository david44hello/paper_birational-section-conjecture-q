# Comparator configuration

`Challenge.lean` states every result listed in `comparator.json`, with its proof left open. `lake comparator`
checks that the library `BirationalSectionQ` proves each of these statements exactly, using only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## How to verify

Copy the contents of `../lean/` into one workspace, put this folder's files beside them (this folder's
`lakefile.toml` replaces the one from `../lean/`), then run:

```bash
lake comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
