import RareSupport

/-!
# Summing the relative costs over nonempty subsets
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X : Finset V} {u : ℝ}

variable {P Q : Finset V → Prop} {c z w g h α' β' : ℝ} {T : Finset V} {s : ℕ}

namespace Sprinkle
variable {f g₀ : Finset V → ℝ} {L K M : ℕ}

omit [DecidableEq V] in
theorem exp_small (hx : 0 ≤ x) (hx' : x ≤ 1/2) : Real.exp x - 1 ≤ 2*x := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg,←one_div] at h
  have hh := (le_div_iff₀ (Real.exp_pos x)).mp h
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-x)
  nlinarith

omit [DecidableEq V] in
theorem volume (hc : 0 ≤ c) (hz : 1 ≤ z) (hn : (W.card:ℝ) ≤ z)
    (h : c*z^2 ≤ 1/64) :
    c ≤ 1/2 ∧ (1+c)^W.card - 1 ≤ 1/(32*z) := by
  have hp : 0 < z := by linarith
  have hb : (W.card:ℝ)*c*z ≤ 1/64 := by
    calc
      _ ≤ z*c*z := by gcongr
      _ = c*z^2 := by ring
      _ ≤ _ := h
  have hs : (W.card:ℝ)*c ≤ 1/2 := by
    nlinarith [show 0 ≤ (W.card:ℝ)*c by positivity]
  refine ⟨by nlinarith [mul_nonneg hc (show 0 ≤ z^2 - 1 by nlinarith)],?_⟩
  calc
    _ ≤ (Real.exp c)^W.card - 1 := by
      gcongr
      linarith [Real.add_one_le_exp c]
    _ ≤ 2*(W.card*c) := by rw [←Real.exp_nat_mul];exact exp_small (by positivity) hs
    _ ≤ _ := (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem volume_bill (hc : 0 ≤ c) (hb : Based G W) :
    bill c G ≤ (1+c)^W.card - 1 := by
  have h : G ⊆ W.powerset.erase ∅ := fun S hs =>
    mem_erase.mpr ⟨(hb S hs).1.ne_empty,mem_powerset.mpr (hb S hs).2⟩
  rw [bill_sum]
  refine (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans_eq ?_
  rw [sum_erase_eq_sub (mem_powerset.mpr (empty_subset W)),cube_eval,card_empty,pow_zero]

theorem remove_rel (ht : 0 ≤ t)
    (hu : ∀ S ∈ rare H W X t c s, chance t ^ S.card ≤ u) :
    Z H W t X - Z (rare H W X t c s) W t ∅ ≤
      u * Z H W t X * bill c (rare H W X t c s) := by
  refine (remove ht (rare_rank _ _ _ _ _ _).base H X).trans ?_
  rw [bill_sum,mul_sum]
  refine sum_le_sum fun S hs => ?_
  have hp := pow_nonneg (chance_nn ht) S.card
  have hz := (mem_filter.mp hs).2.2.2.2
  refine (mul_le_mul (hu S hs) hz.le (Z_nonneg ht _ _ _) (hp.trans (hu S hs))).trans_eq ?_
  ring

end Sprinkle

end
end Flagship.Containers.Routing
