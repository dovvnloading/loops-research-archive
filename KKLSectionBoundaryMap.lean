import KKLSourceOccurrenceCover

/-! A direct partition of the locked occurrence manifest by numbered source
sections. The two recursive input files belong to Sections 2.7 and 5.
No display-row assignment is used. -/
namespace KKLSectionBoundaryMap
open KKLSourceOccurrenceCover (Site Occurrence occurrences)

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

inductive Section where
  | value | optimism | dichotomy | tame | wave
  | markings | translation | cloning | wanderers
  deriving DecidableEq, Repr

structure Span where
  section : Section
  file : Nat
  first : Nat
  last : Nat
  deriving DecidableEq

def sourceSections : List Section :=
  [.value, .optimism, .dichotomy, .tame, .wave,
   .markings, .translation, .cloning, .wanderers]

def spans : List Span := [
  ⟨.value, 2, 1, 125⟩,
  ⟨.optimism, 0, 688, 749⟩,
  ⟨.dichotomy, 0, 750, 912⟩,
  ⟨.tame, 0, 913, 1141⟩,
  ⟨.tame, 1, 1, 606⟩,
  ⟨.wave, 0, 1142, 1797⟩,
  ⟨.markings, 0, 1839, 2181⟩,
  ⟨.translation, 0, 2182, 2235⟩,
  ⟨.cloning, 0, 2236, 2341⟩,
  ⟨.wanderers, 0, 2342, 2410⟩
]

def owners (s : Site) : List Section :=
  (spans.filter fun b => b.file == s.file &&
    decide (b.first ≤ s.lo) && decide (s.hi ≤ b.last)).map (·.section)

def sectionOccurrences (s : Section) : List Occurrence :=
  occurrences.filter fun o => (owners o.site).contains s

theorem partition_exact :
    occurrences.length = 396 ∧
    occurrences.all (fun o => (owners o.site).length == 1) = true ∧
    (sourceSections.map fun s => (sectionOccurrences s).length) =
      [18, 24, 28, 131, 152, 23, 6, 6, 8] := by
  decide +kernel

theorem wanderers_strict_subcase :
    (sectionOccurrences .wanderers).length = 8 ∧
    0 < (sectionOccurrences .wanderers).length ∧
    (sectionOccurrences .wanderers).length < occurrences.length := by
  decide +kernel

end KKLSectionBoundaryMap
