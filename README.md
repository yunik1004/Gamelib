# Gamelib

Use Gamelib to model game rules in Lean 4, check individual turns and prove that a goal remains reachable throughout a game.

## Install

Use [Lean 4.36.0](lean-toolchain). Add this dependency to your project's `lakefile.toml`.

```toml
[[require]]
name = "gamelib"
git = "https://github.com/yunik1004/Gamelib.git"
rev = "main"
```

Run these commands from your project root.

```sh
lake update gamelib
lake build Gamelib
```

## Check two consecutive turns

Model each turn as a `Window` that includes its start and excludes its end. At tick 10, only the second turn is active.

Save this example as `Check.lean` and run `lake env lean Check.lean`.

```lean
import Gamelib
open Gamelib

def first : Window := ⟨0, 10, by decide⟩
def second : Window := ⟨10, 20, by decide⟩

#guard !first.active 10
#guard second.active 10
#guard !first.overlap second
```

[Module guide](docs/Modules.md) · [Verification guide](docs/Verification.md)
