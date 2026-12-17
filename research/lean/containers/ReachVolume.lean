import ReachPacking

/-!
# Weighted subset volume inside a closed neighborhood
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

open Universality.Pivot
namespace Reach



def Near (H : Graph V) (L : ℕ) : Prop :=
  ∀ v : V, ∃ U : Finset V, U.card ≤ L ∧ ∀ E ∈ H, v ∈ E → E ⊆ U

omit [DecidableEq V] in
theorem Near.down (hn : Near H L) (hd : ∀ F ∈ A, ∃ E ∈ H, F ⊆ E) : Near A L := by
  intro v
  obtain ⟨U,hu,h⟩ := hn v
  refine ⟨U,hu,fun F hf hv => ?_⟩
  obtain ⟨E,he,ha⟩ := hd F hf
  exact ha.trans (h E he (ha hv))

omit [DecidableEq V] in
theorem Near.global (hb : Based H W) : Near H W.card :=
  fun _ => ⟨W,le_rfl,fun E he _ => (hb E he).2⟩

theorem volume (F U : Finset V) (x : ℝ) :
    (∑ E ∈ (F ∪ U).powerset, x^(E \ F).card) = 2^F.card * (1+x)^(U \ F).card := by
  let f := fun v => if v ∉ F then x else (1:ℝ)
  have hw (E : Finset V) : x^(E \ F).card = ∏ v ∈ E, f v := by
    rw [sdiff_eq_filter,←prod_const,prod_filter]
  simp_rw [hw]
  rw [←prod_one_add,←prod_sdiff (subset_union_left (s₁:=F) (s₂:=U)),union_comm,
    union_sdiff_self,mul_comm]
  congr 1
  · exact (prod_congr rfl (fun v hv => show 1+f v = 2 by simp [f,hv];norm_num)).trans (prod_const _)
  exact (prod_congr rfl (fun v hv => show 1+f v = 1+x by simp [f,(mem_sdiff.mp hv).2])).trans (prod_const _)

theorem volume_bound (hp : 0 ≤ p) (hh : 1 ≤ h) (hs : U.card * p ≤ F.card * h)
    (ha : ∀ E ∈ A, E ⊆ U ∧ E.card = F.card) :
    (∑ E ∈ A, p^(E \ F).card) ≤ (8*h)^F.card := by
  have hh₀ : 0 < h := by linarith
  have h1 : (∑ E ∈ A, p^(E \ F).card) ≤
      h^F.card * ∑ E ∈ (F ∪ U).powerset, (p/h)^(E \ F).card := by
    rw [mul_sum]
    refine le_trans (b:=∑ E ∈ A,h^F.card*(p/h)^(E \ F).card) (sum_le_sum fun E he => ?_)
      (sum_le_sum_of_subset_of_nonneg
        (fun E he => mem_powerset.mpr ((ha E he).1.trans subset_union_right)) (fun _ _ _ => by positivity))
    have hb := (card_le_card (show E \ F ⊆ E from sdiff_subset)).trans_eq (ha E he).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hh hb) (by positivity))
    rw [←mul_pow,mul_div_cancel₀ _ hh₀.ne']
  rw [volume] at h1
  have h2 : (1+p/h)^(U \ F).card ≤ (4:ℝ)^F.card := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+p/h ≤ Real.exp (p/h) by
      rw [add_comm];exact Real.add_one_le_exp _) _).trans ?_
    rw [←Real.exp_nat_mul]
    refine le_trans (b:=Real.exp (F.card*1)) (Real.exp_le_exp.mpr ?_) ?_
    · rw [mul_one,←mul_div_assoc,div_le_iff₀ hh₀]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) hp).trans hs
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  refine h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
    (by positivity)).trans_eq ?_)
  rw [←mul_pow,←mul_pow]
  ring


end Reach
end Sprinkle

end
end Flagship.Containers.Routing
