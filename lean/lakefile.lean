import Lake
open Lake DSL
package «ao_verified»
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "bd681bc33a22201938feb3796dfad236496726dd"
@[default_target] lean_lib AO
