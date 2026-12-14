import Lake
open Lake DSL

package DumerZinovievDistanceFive where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.29.0-rc6"

@[default_target]
lean_lib DumerZinovievDistanceFive where
  roots := #[`DumerZinovievDistanceFive.HermitianPuncturing,
    `DumerZinovievDistanceFive.ParentCode,
    `DumerZinovievDistanceFive.PunctureCode,
    `DumerZinovievDistanceFive.ExplicitConstruction,
    `DumerZinovievDistanceFive.WeightEnumerator,
    `DumerZinovievDistanceFive.MaximumPunctureWeight,
    `DumerZinovievDistanceFive.StabilizerCodes,
    `DumerZinovievDistanceFive.DimensionBounds]
