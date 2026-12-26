import ClockGibbs
import ClockColors

/-!
# Entropy contraction under heterogeneous thinning
-/
namespace Flagship.Containers.Routing.Vertex
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {P p a b c d α β γ : V → ℝ}
variable {q t s x y z w u₀ ρ ℓ δ η : ℝ} {j k r m n : ℕ}
abbrev eighth : V → ℝ := ray (1/8)
theorem e_pos : (0 : V → ℝ) ≺ eighth := strict_ray (by norm_num)
theorem e_lt : (eighth : V → ℝ) ≺ 1 := ray_lt (by norm_num)
theorem tiny_lt (hb : β ≤ eighth) : β ≺ 1 := fun i => (hb i).trans_lt (e_lt i)

theorem product_eight (hp : 0 ≺ p) (hp' : p ≺ 1) (hb : 0 ≺ β) (hb' : β ≤ eighth)
    (W : Finset V) (l : Finset V → ℝ) :
    avg W p (fun X => exp (8*avg X β l)) ≤
      exp (8*log (avg W (p*β) (fun X => exp (l X)))) := by
  classical
  have hl : β ≺ 1 := tiny_lt hb'
  have ha := (mul_rate hp hl).trans hp'
  have h₀ := times_pos hp hb
  induction W using Finset.induction_on generalizing l with
  | empty => simp
  | @insert i W hi ih =>
    rw [avg_insert hi,avg_insert hi,Pi.mul_apply]
    refine le_trans ?_ (Erasure.eighth_bit (hp i).le (hp' i).le (hb i).le (by exact hb' i)
      (avg_pos h₀ ha (fun _ _ => exp_pos _)) (avg_pos h₀ ha (fun _ _ => exp_pos _)))
    refine add_le_add (mul_le_mul_of_nonneg_left (ih l) (sub_nonneg.mpr (hp' i).le))
      (mul_le_mul_of_nonneg_left ?_ (hp i).le)
    let l' := fun X => l (insert i X)
    refine le_trans ?_ (exp_holder (f:=fun X => 8 * avg X β l)
      (g:=fun X => 8 * avg X β l') hp.le hp'.le (hb i).le (hl i).le (ih l) (ih l'))
    refine le_of_eq (avg_congr (fun X hx => ?_) _)
    rw [avg_insert (show i ∉ X from fun h => hi (hx h))]
    unfold l'
    congr 1
    ring

theorem dual_thin (hf : Density W p f) (hb : 0 ≺ β) (hb' : β ≤ eighth)
    (l : Finset V → ℝ) :
    ex W p f (fun X => avg X β l) ≤
      ent W p f / 8 + log (avg W (p*β) (fun X => exp (l X))) := by
  have hu := dual_le hf (fun X => 8 * avg X β l)
  rw [ex_scale] at hu
  have he := log_le_log
    (avg_pos hf.pos hf.small (f:=fun X => exp (8*avg X β l)) (fun _ _ => exp_pos _))
    (product_eight hf.pos hf.small hb hb' W l)
  rw [log_exp] at he
  linarith

theorem ent_proj [DecidableEq V] (hf : Density W p f) (hb : 0 ≺ β) (hb' : β ≤ eighth) :
    ent W (p*β) (proj W p β f) ≤ ent W p f / 8 := by
  have hu : β ≺ 1 := tiny_lt hb'
  refine dual_bound (hf.proj hb hu) (fun l => ?_)
  rw [proj_ex hf hu]
  exact dual_thin hf hb hb' _

theorem avg_positive_at (hp : 0 ≺ p) (hp' : p ≺ 1) (hf : ∀ X ⊆ W, 0 ≤ f X)
    (hx : X ⊆ W) (hpX : 0 < f X) : 0 < avg W p f := by
  have hh := avg_strict hp hp' (f:=fun _ => 0) (g:=f) hf hx hpX
  rwa [avg_const] at hh

theorem avg_witness (hp : 0 ≺ p) (hp' : p ≺ 1) (hh : 0 < avg W p f) :
    ∃ X, X ⊆ W ∧ 0 < f X := by
  by_contra! hx
  exact (not_le.mpr hh) (avg_mono hp.le hp'.le hx)

variable [DecidableEq V]

theorem proj_above (hf : Density W p f) (hb : β ≺ 1)
    (hX : X ⊆ W) (hY : Y ⊆ X) (hu : 0 < f X) :
    0 < proj W p β f Y := by
  have ht := mul_rate hf.pos hb
  refine avg_positive_at (rem_pos ht hf.small) (rem_lt ht hf.small)
    (fun Z hz => hf.nn _ (union_subset (hY.trans hX) hz)) hX ?_
  rwa [union_eq_right.mpr hY]

theorem proj_below (hf : Density W p f) (hb : β ≺ 1) (hY : Y ⊆ W)
    (hu : 0 < proj W p β f Y) :
    ∃ X, X ⊆ W ∧ Y ⊆ X ∧ 0 < f X := by
  have ht := mul_rate hf.pos hb
  obtain ⟨Z,hz,h⟩ := avg_witness (rem_pos ht hf.small) (rem_lt ht hf.small) hu
  exact ⟨Y ∪ Z,union_subset hY hz,subset_union_left,h⟩

end
end Flagship.Containers.Routing.Vertex
