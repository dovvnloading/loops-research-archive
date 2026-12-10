import DyadicOrbitBalls
import PersistenceDefects

/-!
# An actual finite escape wall near the period-two root

The wall and both endpoint trapping disks are checked by integer
arithmetic with universal outward-rounding soundness. No external
ray-landing or critical-basin theorem is used for this finite witness.
-/
namespace LoopsBasilicaFiniteBarrier

open Set Metric
open LoopsDyadicOrbitBalls LoopsPersistentParameterJoins
open LoopsRationalParameterGrid LoopsPersistenceDefects LoopsPersistentDiskGraph
open LoopsQuadraticTrappingEscape LoopsQuadraticTransversality

def wallRe : ℤ := -13835058055282163712

noncomputable def wallParam (y : ℝ) : ℂ := ⟨-3/4,y⟩
def mid (lo hi : ℕ) : ℕ := (lo+hi)/2
def width (lo hi : ℕ) : ℕ := max (mid lo hi-lo) (hi-mid lo hi)

theorem mid_bounds (lo hi : ℕ) (h : lo ≤ hi) :
    lo ≤ mid lo hi ∧ mid lo hi ≤ hi := by
  unfold mid
  omega

theorem wall_input_ball (lo hi : ℕ) (y : ℝ) (h : lo ≤ hi)
    (hl : (lo:ℝ)/SR ≤ y) (hh : y ≤ (hi:ℝ)/SR) :
    ‖wallParam y-point wallRe (mid lo hi:ℤ)‖ ≤ (width lo hi:ℝ)/SR := by
  obtain ⟨hmlo,hmhi⟩ := mid_bounds lo hi h
  have h₁ : mid lo hi ≤ lo+width lo hi := by
    have ht := le_max_left (mid lo hi-lo) (hi-mid lo hi)
    unfold width
    omega
  have h₂ : hi ≤ mid lo hi+width lo hi := by
    have ht := le_max_right (mid lo hi-lo) (hi-mid lo hi)
    unfold width
    omega
  have h₁' : (mid lo hi:ℝ) ≤ (lo:ℝ)+(width lo hi:ℝ) := by exact_mod_cast h₁
  have h₂' : (hi:ℝ) ≤ (mid lo hi:ℝ)+(width lo hi:ℝ) := by exact_mod_cast h₂
  have h₁d := div_le_div_of_nonneg_right h₁' SR_pos.le
  have h₂d := div_le_div_of_nonneg_right h₂' SR_pos.le
  rw [add_div] at h₁d h₂d
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have hre : (wallParam y-point wallRe (mid lo hi:ℤ)).re = 0 := by
    norm_num [wallParam,point,wallRe,SR,S,Complex.sub_re]
  rw [hre,abs_zero,zero_add]
  change |y-((mid lo hi:ℤ):ℝ)/SR| ≤ (width lo hi:ℝ)/SR
  push_cast
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def bandCheck (N lo hi : ℕ) : Bool :=
  escapeFrom wallRe (mid lo hi:ℤ) (width lo hi) N zero

def wallCheck (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,lo,hi => bandCheck N lo hi
  | f+1,lo,hi =>
    if bandCheck N lo hi then true
    else wallCheck N f lo (mid lo hi) && wallCheck N f (mid lo hi) hi

theorem bandCheck_sound (N lo hi : ℕ) (y : ℝ) (h : lo ≤ hi)
    (hl : (lo:ℝ)/SR ≤ y) (hh : y ≤ (hi:ℝ)/SR)
    (hb : bandCheck N lo hi = true) :
    ∃ k ≤ N, 5 < ‖QuadraticEscape.orbit (wallParam y) k 0‖ :=
  escapeFrom_sound wallRe (mid lo hi:ℤ) (width lo hi) (wallParam y)
    (wall_input_ball lo hi y h hl hh) N zero 0 zero_encloses hb

theorem wallCheck_sound (N fuel lo hi : ℕ) (y : ℝ) (h : lo ≤ hi)
    (hl : (lo:ℝ)/SR ≤ y) (hh : y ≤ (hi:ℝ)/SR)
    (hb : wallCheck N fuel lo hi = true) :
    ∃ k ≤ N, 5 < ‖QuadraticEscape.orbit (wallParam y) k 0‖ := by
  induction fuel generalizing lo hi with
  | zero => exact bandCheck_sound N lo hi y h hl hh hb
  | succ f ih =>
    by_cases hband : bandCheck N lo hi = true
    · exact bandCheck_sound N lo hi y h hl hh hband
    · have hp : wallCheck N f lo (mid lo hi) = true ∧
          wallCheck N f (mid lo hi) hi = true := by
        simpa [wallCheck,hband] using hb
      obtain ⟨hmlo,hmhi⟩ := mid_bounds lo hi h
      by_cases hy : y ≤ (mid lo hi:ℝ)/SR
      · exact ih lo (mid lo hi) hmlo hl hy hp.1
      · exact ih (mid lo hi) hi hmhi (le_of_not_ge hy) hh hp.2

/-- Two successful closed subinterval certificates imply success of their union.
The parent may also succeed on its own; no negative computational test is needed. -/
private theorem wallCheck_combine (N f lo hi : ℕ)
    (hl : wallCheck N f lo (mid lo hi) = true)
    (hr : wallCheck N f (mid lo hi) hi = true) :
    wallCheck N (f+1) lo hi = true := by
  simp [wallCheck,hl,hr]

/- Each of the 64 initial subintervals is checked separately by proof-producing
   call-by-value reduction, rather than one giant kernel normalization. -/
section
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
-- The proof-producing evaluator has a separate symbolic-step budget (Lean 4.32).
-- Each closed block is still checked independently; no computation axiom is used.
set_option cbv.maxSteps 50000000
private theorem wallBlock_0_0 : wallCheck 54 10 1152921504606846976 1188950301625810944 = true := by cbv
private theorem wallBlock_0_1 : wallCheck 54 10 1188950301625810944 1224979098644774912 = true := by cbv
private theorem wallBlock_0_2 : wallCheck 54 10 1224979098644774912 1261007895663738880 = true := by cbv
private theorem wallBlock_0_3 : wallCheck 54 10 1261007895663738880 1297036692682702848 = true := by cbv
private theorem wallBlock_0_4 : wallCheck 54 10 1297036692682702848 1333065489701666816 = true := by cbv
private theorem wallBlock_0_5 : wallCheck 54 10 1333065489701666816 1369094286720630784 = true := by cbv
private theorem wallBlock_0_6 : wallCheck 54 10 1369094286720630784 1405123083739594752 = true := by cbv
private theorem wallBlock_0_7 : wallCheck 54 10 1405123083739594752 1441151880758558720 = true := by cbv
private theorem wallBlock_0_8 : wallCheck 54 10 1441151880758558720 1477180677777522688 = true := by cbv
private theorem wallBlock_0_9 : wallCheck 54 10 1477180677777522688 1513209474796486656 = true := by cbv
private theorem wallBlock_0_10 : wallCheck 54 10 1513209474796486656 1549238271815450624 = true := by cbv
private theorem wallBlock_0_11 : wallCheck 54 10 1549238271815450624 1585267068834414592 = true := by cbv
private theorem wallBlock_0_12 : wallCheck 54 10 1585267068834414592 1621295865853378560 = true := by cbv
private theorem wallBlock_0_13 : wallCheck 54 10 1621295865853378560 1657324662872342528 = true := by cbv
private theorem wallBlock_0_14 : wallCheck 54 10 1657324662872342528 1693353459891306496 = true := by cbv
private theorem wallBlock_0_15 : wallCheck 54 10 1693353459891306496 1729382256910270464 = true := by cbv
private theorem wallBlock_0_16 : wallCheck 54 10 1729382256910270464 1765411053929234432 = true := by cbv
private theorem wallBlock_0_17 : wallCheck 54 10 1765411053929234432 1801439850948198400 = true := by cbv
private theorem wallBlock_0_18 : wallCheck 54 10 1801439850948198400 1837468647967162368 = true := by cbv
private theorem wallBlock_0_19 : wallCheck 54 10 1837468647967162368 1873497444986126336 = true := by cbv
private theorem wallBlock_0_20 : wallCheck 54 10 1873497444986126336 1909526242005090304 = true := by cbv
private theorem wallBlock_0_21 : wallCheck 54 10 1909526242005090304 1945555039024054272 = true := by cbv
private theorem wallBlock_0_22 : wallCheck 54 10 1945555039024054272 1981583836043018240 = true := by cbv
private theorem wallBlock_0_23 : wallCheck 54 10 1981583836043018240 2017612633061982208 = true := by cbv
private theorem wallBlock_0_24 : wallCheck 54 10 2017612633061982208 2053641430080946176 = true := by cbv
private theorem wallBlock_0_25 : wallCheck 54 10 2053641430080946176 2089670227099910144 = true := by cbv
private theorem wallBlock_0_26 : wallCheck 54 10 2089670227099910144 2125699024118874112 = true := by cbv
private theorem wallBlock_0_27 : wallCheck 54 10 2125699024118874112 2161727821137838080 = true := by cbv
private theorem wallBlock_0_28 : wallCheck 54 10 2161727821137838080 2197756618156802048 = true := by cbv
private theorem wallBlock_0_29 : wallCheck 54 10 2197756618156802048 2233785415175766016 = true := by cbv
private theorem wallBlock_0_30 : wallCheck 54 10 2233785415175766016 2269814212194729984 = true := by cbv
private theorem wallBlock_0_31 : wallCheck 54 10 2269814212194729984 2305843009213693952 = true := by cbv
private theorem wallBlock_0_32 : wallCheck 54 10 2305843009213693952 2341871806232657920 = true := by cbv
private theorem wallBlock_0_33 : wallCheck 54 10 2341871806232657920 2377900603251621888 = true := by cbv
private theorem wallBlock_0_34 : wallCheck 54 10 2377900603251621888 2413929400270585856 = true := by cbv
private theorem wallBlock_0_35 : wallCheck 54 10 2413929400270585856 2449958197289549824 = true := by cbv
private theorem wallBlock_0_36 : wallCheck 54 10 2449958197289549824 2485986994308513792 = true := by cbv
private theorem wallBlock_0_37 : wallCheck 54 10 2485986994308513792 2522015791327477760 = true := by cbv
private theorem wallBlock_0_38 : wallCheck 54 10 2522015791327477760 2558044588346441728 = true := by cbv
private theorem wallBlock_0_39 : wallCheck 54 10 2558044588346441728 2594073385365405696 = true := by cbv
private theorem wallBlock_0_40 : wallCheck 54 10 2594073385365405696 2630102182384369664 = true := by cbv
private theorem wallBlock_0_41 : wallCheck 54 10 2630102182384369664 2666130979403333632 = true := by cbv
private theorem wallBlock_0_42 : wallCheck 54 10 2666130979403333632 2702159776422297600 = true := by cbv
private theorem wallBlock_0_43 : wallCheck 54 10 2702159776422297600 2738188573441261568 = true := by cbv
private theorem wallBlock_0_44 : wallCheck 54 10 2738188573441261568 2774217370460225536 = true := by cbv
private theorem wallBlock_0_45 : wallCheck 54 10 2774217370460225536 2810246167479189504 = true := by cbv
private theorem wallBlock_0_46 : wallCheck 54 10 2810246167479189504 2846274964498153472 = true := by cbv
private theorem wallBlock_0_47 : wallCheck 54 10 2846274964498153472 2882303761517117440 = true := by cbv
private theorem wallBlock_0_48 : wallCheck 54 10 2882303761517117440 2918332558536081408 = true := by cbv
private theorem wallBlock_0_49 : wallCheck 54 10 2918332558536081408 2954361355555045376 = true := by cbv
private theorem wallBlock_0_50 : wallCheck 54 10 2954361355555045376 2990390152574009344 = true := by cbv
private theorem wallBlock_0_51 : wallCheck 54 10 2990390152574009344 3026418949592973312 = true := by cbv
private theorem wallBlock_0_52 : wallCheck 54 10 3026418949592973312 3062447746611937280 = true := by cbv
private theorem wallBlock_0_53 : wallCheck 54 10 3062447746611937280 3098476543630901248 = true := by cbv
private theorem wallBlock_0_54 : wallCheck 54 10 3098476543630901248 3134505340649865216 = true := by cbv
private theorem wallBlock_0_55 : wallCheck 54 10 3134505340649865216 3170534137668829184 = true := by cbv
private theorem wallBlock_0_56 : wallCheck 54 10 3170534137668829184 3206562934687793152 = true := by cbv
private theorem wallBlock_0_57 : wallCheck 54 10 3206562934687793152 3242591731706757120 = true := by cbv
private theorem wallBlock_0_58 : wallCheck 54 10 3242591731706757120 3278620528725721088 = true := by cbv
private theorem wallBlock_0_59 : wallCheck 54 10 3278620528725721088 3314649325744685056 = true := by cbv
private theorem wallBlock_0_60 : wallCheck 54 10 3314649325744685056 3350678122763649024 = true := by cbv
private theorem wallBlock_0_61 : wallCheck 54 10 3350678122763649024 3386706919782612992 = true := by cbv
private theorem wallBlock_0_62 : wallCheck 54 10 3386706919782612992 3422735716801576960 = true := by cbv
private theorem wallBlock_0_63 : wallCheck 54 10 3422735716801576960 3458764513820540928 = true := by cbv
private theorem wallBlock_1_0 : wallCheck 54 11 1152921504606846976 1224979098644774912 = true :=
  wallCheck_combine 54 10 1152921504606846976 1224979098644774912 wallBlock_0_0 wallBlock_0_1
private theorem wallBlock_1_1 : wallCheck 54 11 1224979098644774912 1297036692682702848 = true :=
  wallCheck_combine 54 10 1224979098644774912 1297036692682702848 wallBlock_0_2 wallBlock_0_3
private theorem wallBlock_1_2 : wallCheck 54 11 1297036692682702848 1369094286720630784 = true :=
  wallCheck_combine 54 10 1297036692682702848 1369094286720630784 wallBlock_0_4 wallBlock_0_5
private theorem wallBlock_1_3 : wallCheck 54 11 1369094286720630784 1441151880758558720 = true :=
  wallCheck_combine 54 10 1369094286720630784 1441151880758558720 wallBlock_0_6 wallBlock_0_7
private theorem wallBlock_1_4 : wallCheck 54 11 1441151880758558720 1513209474796486656 = true :=
  wallCheck_combine 54 10 1441151880758558720 1513209474796486656 wallBlock_0_8 wallBlock_0_9
private theorem wallBlock_1_5 : wallCheck 54 11 1513209474796486656 1585267068834414592 = true :=
  wallCheck_combine 54 10 1513209474796486656 1585267068834414592 wallBlock_0_10 wallBlock_0_11
private theorem wallBlock_1_6 : wallCheck 54 11 1585267068834414592 1657324662872342528 = true :=
  wallCheck_combine 54 10 1585267068834414592 1657324662872342528 wallBlock_0_12 wallBlock_0_13
private theorem wallBlock_1_7 : wallCheck 54 11 1657324662872342528 1729382256910270464 = true :=
  wallCheck_combine 54 10 1657324662872342528 1729382256910270464 wallBlock_0_14 wallBlock_0_15
private theorem wallBlock_1_8 : wallCheck 54 11 1729382256910270464 1801439850948198400 = true :=
  wallCheck_combine 54 10 1729382256910270464 1801439850948198400 wallBlock_0_16 wallBlock_0_17
private theorem wallBlock_1_9 : wallCheck 54 11 1801439850948198400 1873497444986126336 = true :=
  wallCheck_combine 54 10 1801439850948198400 1873497444986126336 wallBlock_0_18 wallBlock_0_19
private theorem wallBlock_1_10 : wallCheck 54 11 1873497444986126336 1945555039024054272 = true :=
  wallCheck_combine 54 10 1873497444986126336 1945555039024054272 wallBlock_0_20 wallBlock_0_21
private theorem wallBlock_1_11 : wallCheck 54 11 1945555039024054272 2017612633061982208 = true :=
  wallCheck_combine 54 10 1945555039024054272 2017612633061982208 wallBlock_0_22 wallBlock_0_23
private theorem wallBlock_1_12 : wallCheck 54 11 2017612633061982208 2089670227099910144 = true :=
  wallCheck_combine 54 10 2017612633061982208 2089670227099910144 wallBlock_0_24 wallBlock_0_25
private theorem wallBlock_1_13 : wallCheck 54 11 2089670227099910144 2161727821137838080 = true :=
  wallCheck_combine 54 10 2089670227099910144 2161727821137838080 wallBlock_0_26 wallBlock_0_27
private theorem wallBlock_1_14 : wallCheck 54 11 2161727821137838080 2233785415175766016 = true :=
  wallCheck_combine 54 10 2161727821137838080 2233785415175766016 wallBlock_0_28 wallBlock_0_29
private theorem wallBlock_1_15 : wallCheck 54 11 2233785415175766016 2305843009213693952 = true :=
  wallCheck_combine 54 10 2233785415175766016 2305843009213693952 wallBlock_0_30 wallBlock_0_31
private theorem wallBlock_1_16 : wallCheck 54 11 2305843009213693952 2377900603251621888 = true :=
  wallCheck_combine 54 10 2305843009213693952 2377900603251621888 wallBlock_0_32 wallBlock_0_33
private theorem wallBlock_1_17 : wallCheck 54 11 2377900603251621888 2449958197289549824 = true :=
  wallCheck_combine 54 10 2377900603251621888 2449958197289549824 wallBlock_0_34 wallBlock_0_35
private theorem wallBlock_1_18 : wallCheck 54 11 2449958197289549824 2522015791327477760 = true :=
  wallCheck_combine 54 10 2449958197289549824 2522015791327477760 wallBlock_0_36 wallBlock_0_37
private theorem wallBlock_1_19 : wallCheck 54 11 2522015791327477760 2594073385365405696 = true :=
  wallCheck_combine 54 10 2522015791327477760 2594073385365405696 wallBlock_0_38 wallBlock_0_39
private theorem wallBlock_1_20 : wallCheck 54 11 2594073385365405696 2666130979403333632 = true :=
  wallCheck_combine 54 10 2594073385365405696 2666130979403333632 wallBlock_0_40 wallBlock_0_41
private theorem wallBlock_1_21 : wallCheck 54 11 2666130979403333632 2738188573441261568 = true :=
  wallCheck_combine 54 10 2666130979403333632 2738188573441261568 wallBlock_0_42 wallBlock_0_43
private theorem wallBlock_1_22 : wallCheck 54 11 2738188573441261568 2810246167479189504 = true :=
  wallCheck_combine 54 10 2738188573441261568 2810246167479189504 wallBlock_0_44 wallBlock_0_45
private theorem wallBlock_1_23 : wallCheck 54 11 2810246167479189504 2882303761517117440 = true :=
  wallCheck_combine 54 10 2810246167479189504 2882303761517117440 wallBlock_0_46 wallBlock_0_47
private theorem wallBlock_1_24 : wallCheck 54 11 2882303761517117440 2954361355555045376 = true :=
  wallCheck_combine 54 10 2882303761517117440 2954361355555045376 wallBlock_0_48 wallBlock_0_49
private theorem wallBlock_1_25 : wallCheck 54 11 2954361355555045376 3026418949592973312 = true :=
  wallCheck_combine 54 10 2954361355555045376 3026418949592973312 wallBlock_0_50 wallBlock_0_51
private theorem wallBlock_1_26 : wallCheck 54 11 3026418949592973312 3098476543630901248 = true :=
  wallCheck_combine 54 10 3026418949592973312 3098476543630901248 wallBlock_0_52 wallBlock_0_53
private theorem wallBlock_1_27 : wallCheck 54 11 3098476543630901248 3170534137668829184 = true :=
  wallCheck_combine 54 10 3098476543630901248 3170534137668829184 wallBlock_0_54 wallBlock_0_55
private theorem wallBlock_1_28 : wallCheck 54 11 3170534137668829184 3242591731706757120 = true :=
  wallCheck_combine 54 10 3170534137668829184 3242591731706757120 wallBlock_0_56 wallBlock_0_57
private theorem wallBlock_1_29 : wallCheck 54 11 3242591731706757120 3314649325744685056 = true :=
  wallCheck_combine 54 10 3242591731706757120 3314649325744685056 wallBlock_0_58 wallBlock_0_59
private theorem wallBlock_1_30 : wallCheck 54 11 3314649325744685056 3386706919782612992 = true :=
  wallCheck_combine 54 10 3314649325744685056 3386706919782612992 wallBlock_0_60 wallBlock_0_61
private theorem wallBlock_1_31 : wallCheck 54 11 3386706919782612992 3458764513820540928 = true :=
  wallCheck_combine 54 10 3386706919782612992 3458764513820540928 wallBlock_0_62 wallBlock_0_63
private theorem wallBlock_2_0 : wallCheck 54 12 1152921504606846976 1297036692682702848 = true :=
  wallCheck_combine 54 11 1152921504606846976 1297036692682702848 wallBlock_1_0 wallBlock_1_1
private theorem wallBlock_2_1 : wallCheck 54 12 1297036692682702848 1441151880758558720 = true :=
  wallCheck_combine 54 11 1297036692682702848 1441151880758558720 wallBlock_1_2 wallBlock_1_3
private theorem wallBlock_2_2 : wallCheck 54 12 1441151880758558720 1585267068834414592 = true :=
  wallCheck_combine 54 11 1441151880758558720 1585267068834414592 wallBlock_1_4 wallBlock_1_5
private theorem wallBlock_2_3 : wallCheck 54 12 1585267068834414592 1729382256910270464 = true :=
  wallCheck_combine 54 11 1585267068834414592 1729382256910270464 wallBlock_1_6 wallBlock_1_7
private theorem wallBlock_2_4 : wallCheck 54 12 1729382256910270464 1873497444986126336 = true :=
  wallCheck_combine 54 11 1729382256910270464 1873497444986126336 wallBlock_1_8 wallBlock_1_9
private theorem wallBlock_2_5 : wallCheck 54 12 1873497444986126336 2017612633061982208 = true :=
  wallCheck_combine 54 11 1873497444986126336 2017612633061982208 wallBlock_1_10 wallBlock_1_11
private theorem wallBlock_2_6 : wallCheck 54 12 2017612633061982208 2161727821137838080 = true :=
  wallCheck_combine 54 11 2017612633061982208 2161727821137838080 wallBlock_1_12 wallBlock_1_13
private theorem wallBlock_2_7 : wallCheck 54 12 2161727821137838080 2305843009213693952 = true :=
  wallCheck_combine 54 11 2161727821137838080 2305843009213693952 wallBlock_1_14 wallBlock_1_15
private theorem wallBlock_2_8 : wallCheck 54 12 2305843009213693952 2449958197289549824 = true :=
  wallCheck_combine 54 11 2305843009213693952 2449958197289549824 wallBlock_1_16 wallBlock_1_17
private theorem wallBlock_2_9 : wallCheck 54 12 2449958197289549824 2594073385365405696 = true :=
  wallCheck_combine 54 11 2449958197289549824 2594073385365405696 wallBlock_1_18 wallBlock_1_19
private theorem wallBlock_2_10 : wallCheck 54 12 2594073385365405696 2738188573441261568 = true :=
  wallCheck_combine 54 11 2594073385365405696 2738188573441261568 wallBlock_1_20 wallBlock_1_21
private theorem wallBlock_2_11 : wallCheck 54 12 2738188573441261568 2882303761517117440 = true :=
  wallCheck_combine 54 11 2738188573441261568 2882303761517117440 wallBlock_1_22 wallBlock_1_23
private theorem wallBlock_2_12 : wallCheck 54 12 2882303761517117440 3026418949592973312 = true :=
  wallCheck_combine 54 11 2882303761517117440 3026418949592973312 wallBlock_1_24 wallBlock_1_25
private theorem wallBlock_2_13 : wallCheck 54 12 3026418949592973312 3170534137668829184 = true :=
  wallCheck_combine 54 11 3026418949592973312 3170534137668829184 wallBlock_1_26 wallBlock_1_27
private theorem wallBlock_2_14 : wallCheck 54 12 3170534137668829184 3314649325744685056 = true :=
  wallCheck_combine 54 11 3170534137668829184 3314649325744685056 wallBlock_1_28 wallBlock_1_29
private theorem wallBlock_2_15 : wallCheck 54 12 3314649325744685056 3458764513820540928 = true :=
  wallCheck_combine 54 11 3314649325744685056 3458764513820540928 wallBlock_1_30 wallBlock_1_31
private theorem wallBlock_3_0 : wallCheck 54 13 1152921504606846976 1441151880758558720 = true :=
  wallCheck_combine 54 12 1152921504606846976 1441151880758558720 wallBlock_2_0 wallBlock_2_1
private theorem wallBlock_3_1 : wallCheck 54 13 1441151880758558720 1729382256910270464 = true :=
  wallCheck_combine 54 12 1441151880758558720 1729382256910270464 wallBlock_2_2 wallBlock_2_3
private theorem wallBlock_3_2 : wallCheck 54 13 1729382256910270464 2017612633061982208 = true :=
  wallCheck_combine 54 12 1729382256910270464 2017612633061982208 wallBlock_2_4 wallBlock_2_5
private theorem wallBlock_3_3 : wallCheck 54 13 2017612633061982208 2305843009213693952 = true :=
  wallCheck_combine 54 12 2017612633061982208 2305843009213693952 wallBlock_2_6 wallBlock_2_7
private theorem wallBlock_3_4 : wallCheck 54 13 2305843009213693952 2594073385365405696 = true :=
  wallCheck_combine 54 12 2305843009213693952 2594073385365405696 wallBlock_2_8 wallBlock_2_9
private theorem wallBlock_3_5 : wallCheck 54 13 2594073385365405696 2882303761517117440 = true :=
  wallCheck_combine 54 12 2594073385365405696 2882303761517117440 wallBlock_2_10 wallBlock_2_11
private theorem wallBlock_3_6 : wallCheck 54 13 2882303761517117440 3170534137668829184 = true :=
  wallCheck_combine 54 12 2882303761517117440 3170534137668829184 wallBlock_2_12 wallBlock_2_13
private theorem wallBlock_3_7 : wallCheck 54 13 3170534137668829184 3458764513820540928 = true :=
  wallCheck_combine 54 12 3170534137668829184 3458764513820540928 wallBlock_2_14 wallBlock_2_15
private theorem wallBlock_4_0 : wallCheck 54 14 1152921504606846976 1729382256910270464 = true :=
  wallCheck_combine 54 13 1152921504606846976 1729382256910270464 wallBlock_3_0 wallBlock_3_1
private theorem wallBlock_4_1 : wallCheck 54 14 1729382256910270464 2305843009213693952 = true :=
  wallCheck_combine 54 13 1729382256910270464 2305843009213693952 wallBlock_3_2 wallBlock_3_3
private theorem wallBlock_4_2 : wallCheck 54 14 2305843009213693952 2882303761517117440 = true :=
  wallCheck_combine 54 13 2305843009213693952 2882303761517117440 wallBlock_3_4 wallBlock_3_5
private theorem wallBlock_4_3 : wallCheck 54 14 2882303761517117440 3458764513820540928 = true :=
  wallCheck_combine 54 13 2882303761517117440 3458764513820540928 wallBlock_3_6 wallBlock_3_7
private theorem wallBlock_5_0 : wallCheck 54 15 1152921504606846976 2305843009213693952 = true :=
  wallCheck_combine 54 14 1152921504606846976 2305843009213693952 wallBlock_4_0 wallBlock_4_1
private theorem wallBlock_5_1 : wallCheck 54 15 2305843009213693952 3458764513820540928 = true :=
  wallCheck_combine 54 14 2305843009213693952 3458764513820540928 wallBlock_4_2 wallBlock_4_3
private theorem wallBlock_6_0 : wallCheck 54 16 1152921504606846976 3458764513820540928 = true :=
  wallCheck_combine 54 15 1152921504606846976 3458764513820540928 wallBlock_5_0 wallBlock_5_1
end

/-- Exact interval certification of the whole continuous wall. -/
theorem wall_certificate :
    wallCheck 54 16 (S/16) (3*S/16) = true := wallBlock_6_0

theorem wall_escape (y : ℝ) (hl : 1/16 ≤ y) (hh : y ≤ 3/16) :
    ∃ k ≤ 54, 5 < ‖QuadraticEscape.orbit (wallParam y) k 0‖ := by
  apply wallCheck_sound 54 16 (S/16) (3*S/16) y (by decide)
  · have hlo : ((S/16 : ℕ) : ℝ)/SR = 1/16 := by norm_num [SR,S]
    rwa [hlo]
  · have hhi : ((3*S/16 : ℕ) : ℝ)/SR = 3/16 := by norm_num [SR,S]
    rwa [hhi]
  · exact wall_certificate

theorem wall_absent_stage (y : ℝ) (hl : 1/16 ≤ y) (hh : y ≤ 3/16) :
    wallParam y ∉ stage 54 := by
  obtain ⟨k,hk,he⟩ := wall_escape y hl hh
  intro h
  exact (not_lt_of_ge (((stage_iff 54 (wallParam y)).mp h).2 k hk)) he

/-- Quadratic displacement about an arbitrary approximate center. -/
theorem displacement_bound (c w z : ℂ) (U R : ℝ) (hU : 0 ≤ U)
    (hR : 0 ≤ R) (hw : ‖w‖ ≤ U) (hz : ‖z-w‖ ≤ R) :
    ‖(z^2+c)-(w^2+c)‖ ≤ (2*U+R)*R := by
  have hsum : ‖z+w‖ ≤ 2*U+R := by
    have htr : ‖z+w‖ ≤ ‖z-w‖+‖w+w‖ := by
      rw [show z+w=(z-w)+(w+w) by abel]
      exact norm_add_le _ _
    linarith [norm_add_le w w]
  rw [show (z^2+c)-(w^2+c)=(z-w)*(z+w) by ring,norm_mul]
  calc
    _ ≤ R*(2*U+R) := mul_le_mul hz hsum (norm_nonneg _) hR
    _ = _ := by ring

theorem trap_one (c w : ℂ) (U R E : ℝ)
    (hU : 0 ≤ U) (hR : 0 ≤ R) (hw : ‖w‖ ≤ U)
    (he : ‖w^2+c-w‖ ≤ E) (htrap : E+(2*U+R)*R ≤ R) :
    ∀ z : ℂ, ‖z-w‖ ≤ R → ‖QuadraticEscape.orbit c 1 z-w‖ ≤ R := by
  intro z hz
  change ‖z^2+c-w‖ ≤ R
  rw [show z^2+c-w=((z^2+c)-(w^2+c))+(w^2+c-w) by ring]
  exact (norm_add_le _ _).trans
    ((add_le_add (displacement_bound c w z U R hU hR hw hz) he).trans
      (by linarith))

theorem trap_two (c w : ℂ) (U V R E : ℝ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hR : 0 ≤ R)
    (hw : ‖w‖ ≤ U) (hv : ‖w^2+c‖ ≤ V)
    (he : ‖(w^2+c)^2+c-w‖ ≤ E)
    (htrap : E+(2*V+(2*U+R)*R)*((2*U+R)*R) ≤ R) :
    ∀ z : ℂ, ‖z-w‖ ≤ R → ‖QuadraticEscape.orbit c 2 z-w‖ ≤ R := by
  intro z hz
  have h1 := displacement_bound c w z U R hU hR hw hz
  have hD : 0 ≤ (2*U+R)*R := by positivity
  have h2 := displacement_bound c (w^2+c) (z^2+c) V ((2*U+R)*R)
    hV hD hv h1
  change ‖(z^2+c)^2+c-w‖ ≤ R
  rw [show (z^2+c)^2+c-w=
    (((z^2+c)^2+c)-((w^2+c)^2+c))+((w^2+c)^2+c-w) by ring]
  exact (norm_add_le _ _).trans ((add_le_add h2 he).trans (by linarith))

/-- A critical orbit which enters a verified positive-return trap belongs
to the actual bounded critical-orbit parameter set. -/
theorem trapped_parameter (c w : ℂ) (R : ℝ) (n p : ℕ) (hp : 0 < p)
    (hentry : ‖QuadraticEscape.orbit c n 0-w‖ ≤ R)
    (htrap : ∀ z : ℂ, ‖z-w‖ ≤ R → ‖QuadraticEscape.orbit c p z-w‖ ≤ R) :
    c ∈ parameterSet := by
  let z := QuadraticEscape.orbit c n 0
  have hdist : ∀ k : ℕ, ‖returnOrbit c z (p*k)-w‖ ≤ R := by
    intro k
    induction k with
    | zero => simpa only [Nat.mul_zero,returnOrbit] using hentry
    | succ k ih =>
      rw [Nat.mul_succ,returnOrbit_add_steps,← escapeOrbit_eq_returnOrbit]
      exact htrap _ ih
  have hbound : ∀ k : ℕ, ‖returnOrbit c z (p*k)‖ ≤ ‖w‖+R := by
    intro k
    have htr : ‖returnOrbit c z (p*k)‖ ≤
        ‖returnOrbit c z (p*k)-w‖+‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (returnOrbit c z (p*k)-w) w
    linarith [hdist k]
  have hz := escape_zero_of_bounded_return_subsequence c z p hp (‖w‖+R) hbound
  have he := QuadraticEscape.escape_iterate c 0 n
  change QuadraticEscape.escape c (QuadraticEscape.orbit c n 0) = 0 at hz
  rw [hz] at he
  have hc : QuadraticEscape.escape c 0 = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  exact (QuadraticEscape.escape_zero_iff_bounded c 0).mp hc

def aRe : ℤ := -13546827679130451968
def bRe : ℤ := -14555633995661443072
def yIm : ℤ := 2305843009213693952
def waRe : ℤ := -9115395144915353600
def waIm : ℤ := 1159709795175890944
def wbRe : ℤ := -3844890702320238592
def wbIm : ℤ := -3954210605031751680

noncomputable def a : ℂ := point aRe yIm
noncomputable def b : ℂ := point bRe yIm
noncomputable def wa : ℂ := point waRe waIm
noncomputable def wb : ℂ := point wbRe wbIm

theorem a_coordinates : a.re = -47/64 ∧ a.im = 1/8 := by
  norm_num [a,point,aRe,yIm,SR,S]

theorem b_coordinates : b.re = -101/128 ∧ b.im = 1/8 := by
  norm_num [b,point,bRe,yIm,SR,S]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 50000000 in
theorem a_entry_check : hit (trace aRe yIm 0 1312) waRe waIm (S/512) := by
  decide_cbv

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
set_option cbv.maxSteps 50000000 in
theorem b_entry_check : hit (trace bRe yIm 0 366) wbRe wbIm (S/256) := by
  decide_cbv

theorem norm_le_of_coordinates (z : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (h : z.re^2+z.im^2 ≤ R^2) : ‖z‖ ≤ R := by
  apply (sq_le_sq₀ (norm_nonneg _) hR).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [h]

theorem a_mem_parameter : a ∈ parameterSet := by
  have ht := trace_sound aRe yIm 0 a (by simp [a]) 1312
  have he := hit_sound _ _ waRe waIm (S/512) ht a_entry_check
  apply trapped_parameter a wa (1/512) 1312 1 (by decide)
  · norm_num [wa,SR,S] at he ⊢
    exact he
  · apply trap_one a wa (49813/100000) (1/512) (1/100000000000)
      (by norm_num) (by norm_num)
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wa,point,waRe,waIm,SR,S]
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wa,a,point,waRe,waIm,aRe,yIm,SR,S,pow_two,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im]
    · norm_num

theorem b_mem_parameter : b ∈ parameterSet := by
  have ht := trace_sound bRe yIm 0 b (by simp [b]) 366
  have he := hit_sound _ _ wbRe wbIm (S/256) ht b_entry_check
  apply trapped_parameter b wb (1/256) 366 2 (by decide)
  · norm_num [wb,SR,S] at he ⊢
    exact he
  · apply trap_two b wb (74747/250000) (820079/1000000) (1/256)
      (1/100000000000) (by norm_num) (by norm_num) (by norm_num)
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wb,point,wbRe,wbIm,SR,S]
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wb,b,point,wbRe,wbIm,bRe,yIm,SR,S,pow_two,
        Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    · apply norm_le_of_coordinates _ _ (by norm_num)
      norm_num [wb,b,point,wbRe,wbIm,bRe,yIm,SR,S,pow_two,
        Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im]
    · norm_num

theorem pair_gap : dist a b = 7/128 := by
  have h : a-b = ((7/128:ℝ):ℂ) := by
    apply Complex.ext
    · rw [Complex.sub_re,a_coordinates.1,b_coordinates.1,Complex.ofReal_re]
      norm_num
    · rw [Complex.sub_im,a_coordinates.2,b_coordinates.2,Complex.ofReal_im]
      norm_num
  rw [dist_eq_norm,h,Complex.norm_real,Real.norm_eq_abs]
  norm_num

/-- The two actual bounded parameters are separated in the clipped
54-step carrier by the entire verified vertical escape wall. -/
theorem stage54_obstruction : ¬ JoinWithin (stage 54) (1/16) a b := by
  intro h
  have ha : a ∈ stage 54 := by
    have hm := a_mem_parameter
    rw [← stage_limit] at hm
    exact mem_iInter.mp hm 54
  let C := connectedComponentIn (stage 54 ∩ closedBall a (1/16)) a
  let U : Set ℂ := {z | -3/4 < z.re}
  let V : Set ℂ := {z | z.re < -3/4}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hV : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  have hC : IsPreconnected C := isPreconnected_connectedComponentIn
  have hcov : C ⊆ U ∪ V := by
    intro z hz
    have hsub := connectedComponentIn_subset _ _ hz
    by_cases h1 : -3/4 < z.re
    · exact Or.inl h1
    · by_cases h2 : z.re < -3/4
      · exact Or.inr h2
      · exfalso
        have hre : z.re = -3/4 := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
        have hi : |z.im-1/8| ≤ 1/16 := by
          have hh := Complex.abs_im_le_norm (z-a)
          rw [Complex.sub_im,a_coordinates.2] at hh
          have hh' : ‖z-a‖ ≤ 1/16 := by simpa only [mem_closedBall,dist_eq_norm] using hsub.2
          exact hh.trans hh'
        have hy : 1/16 ≤ z.im ∧ z.im ≤ 3/16 := by
          obtain ⟨hlo,hhi⟩ := abs_le.mp hi
          constructor <;> linarith
        have he : z = wallParam z.im := by
          apply Complex.ext
          · exact hre
          · rfl
        have hm := hsub.1
        rw [he] at hm
        exact wall_absent_stage z.im hy.1 hy.2 hm
  have haC : a ∈ C := mem_connectedComponentIn ⟨ha,mem_closedBall_self (by norm_num)⟩
  have haU : a ∈ U := by change -3/4 < a.re; rw [a_coordinates.1]; norm_num
  have hbV : b ∈ V := by change b.re < -3/4; rw [b_coordinates.1]; norm_num
  obtain ⟨z,_,hzU,hzV⟩ := hC U V hU hV hcov ⟨a,haC,haU⟩ ⟨b,h,hbV⟩
  change -3/4 < z.re at hzU
  change z.re < -3/4 at hzV
  linarith

/-- The obstruction survives every endpoint clock, including clocks
arbitrarily far beyond the finite separating carrier. -/
theorem stage54_failure_all_endpoint_clocks (m : ℕ) (δ : ℝ) (hd : 7/128 < δ) :
    ¬ StageTest stage (1/16) δ 54 m := by
  intro h
  have ha := a_mem_parameter
  have hb := b_mem_parameter
  rw [← stage_limit] at ha hb
  exact stage54_obstruction
    (h a (mem_iInter.mp ha m) b (mem_iInter.mp hb m) (by rwa [pair_gap]))

theorem actual_parameter_obstruction (δ : ℝ) (hd : 7/128 < δ) :
    ¬ GoodAt parameterSet (1/16) δ := by
  intro h
  have hj := h a a_mem_parameter b b_mem_parameter (by rwa [pair_gap])
  apply stage54_obstruction
  apply connectedComponentIn_mono a ?_ hj
  intro z hz
  have hm := hz.1
  rw [← stage_limit] at hm
  exact ⟨mem_iInter.mp hm 54,hz.2⟩

/-- The finite wall persists through all later continuous carrier clocks. -/
theorem stage_failure_all_later_clocks (n m : ℕ) (hn : 54 ≤ n)
    (δ : ℝ) (hd : 7/128 < δ) : ¬ StageTest stage (1/16) δ n m := by
  intro h
  exact stage54_failure_all_endpoint_clocks m δ hd
    (stageTest_mono stage stage_antitone le_rfl le_rfl hn le_rfl h)

/-- A finite physical wall gives an explicit finite-graph bound, not
merely a nonconstructive sufficiently-late carrier clock. -/
theorem wall_forces_grid_failure (n m : ℕ) (hn : 54 ≤ n)
    (r δ : ℝ) (hr : r+mesh n+mesh m ≤ 1/16)
    (hd : 7/128+2*mesh m < δ) : ¬ GridTest rationalGrid r δ n m := by
  intro h
  have ha_m := interior_subset (rationalGrid_padding m a_mem_parameter)
  have hb_m := interior_subset (rationalGrid_padding m b_mem_parameter)
  have ha_n := interior_subset (rationalGrid_padding n a_mem_parameter)
  have hb_n := interior_subset (rationalGrid_padding n b_mem_parameter)
  obtain ⟨x,hx,hax⟩ := (mem_carrier_iff rationalGrid m a).mp ha_m
  obtain ⟨y,hy,hby⟩ := (mem_carrier_iff rationalGrid m b).mp hb_m
  obtain ⟨u,hu,hau⟩ := (mem_carrier_iff rationalGrid n a).mp ha_n
  obtain ⟨v,hv,hbv⟩ := (mem_carrier_iff rationalGrid n b).mp hb_n
  have h1 : dist a x ≤ mesh m := hax
  have h2 : dist b y ≤ mesh m := hby
  have hxy : dist x y < δ := by
    have ht := dist_triangle x a y
    rw [dist_comm x a] at ht
    linarith [dist_triangle a b y,pair_gap]
  have hreach := h x hx y hy hxy u hu v hv ⟨a,hau,hax⟩ ⟨b,hbv,hby⟩
  have hj := localReach_join rationalGrid n x r hreach hau hbv
  apply stage54_obstruction
  apply connectedComponentIn_mono a ?_ hj
  intro z hz
  have hs := localCarrier_subset rationalGrid n x r hz
  refine ⟨stage_antitone hn (rationalGrid_upper n hs.1),?_⟩
  have hzx : dist z x ≤ r+mesh n := hs.2
  change dist z a ≤ 1/16
  linarith [dist_triangle_right z a x]

theorem late_mesh_bound (n : ℕ) (hn : 54 ≤ n) : mesh n ≤ 1/2048 := by
  have h := mesh_error n 2 (by omega)
  norm_num at h
  linarith

/-- Every sufficiently deep clock pair starting at 54 fails at these
explicit rational radii. At the same time the endpoint tolerance plus
both meshes fits inside the carrier radius: no clipping explanation. -/
theorem explicit_graph_failure (n m : ℕ) (hn : 54 ≤ n) (hm : n ≤ m) :
    ¬ GridTest rationalGrid (15/256) (29/512) n m ∧
      (29/512:ℝ)+mesh n+mesh m ≤ 15/256 := by
  have h₁ := late_mesh_bound n hn
  have h₂ := late_mesh_bound m (hn.trans hm)
  exact ⟨wall_forces_grid_failure n m hn _ _ (by linarith) (by linarith),
    by linarith⟩

/-- An exact threshold witness exists below the explicit squared bound
for every such pair of clocks, without enumerating the enormous graph. -/
theorem explicit_squared_defect (n m : ℕ) (hn : 54 ≤ n) (hm : n ≤ m) :
    ∃ s ∈ badSquared rationalGrid n m (15/256), s < (29/512:ℝ)^2 := by
  by_contra h
  push_neg at h
  exact (explicit_graph_failure n m hn hm).1
    ((gridTest_iff_squared_spectrum rationalGrid n m (15/256) (29/512)
      (by norm_num)).mpr h)


/-- The actual scalar modulus at the certified window has this upper
bound without a ray-landing hypothesis. -/
theorem actual_capped_tolerance_bound :
    cappedTolerance parameterSet (1/16) ≤ 7/128 := by
  apply csSup_le (tolerance_candidates_nonempty parameterSet (1/16))
  intro δ hδ
  by_contra hnot
  exact actual_parameter_obstruction δ (lt_of_not_ge hnot) hδ.2.2

end LoopsBasilicaFiniteBarrier
