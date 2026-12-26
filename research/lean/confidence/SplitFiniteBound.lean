import SplitFiniteFactor
import SplitFiniteSlope
import SplitFiniteProject

/-!
# Discounted induction for separated families at any fixed denominator
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {W U S D B : Finset V}
variable {w : V → ℝ} {t s x T d : ℝ}
variable {k m n : ℕ}
variable {f : I → Finset V} {P Q J : Finset I} {i j l : I}

def tilted (b t : ℝ) : ℝ := max (t - 1) (b*t)

theorem tilted_drop {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hx : 0 ≤ x)
    (hr : s ≤ t - x) : tilted b s ≤ tilted b t - b*x := by
  apply max_le
  · linarith [show t-1 ≤ tilted b t from le_max_left _ _,
      mul_le_mul_of_nonneg_right hb' hx]
  linarith [show b*t ≤ tilted b t from le_max_right _ _,
    mul_le_mul_of_nonneg_left hr hb]

theorem OnGrid.jump {K : ℝ} (g : OnGrid w k) (hk : 0 < k) (hK : (k:ℝ) ≤ K)
    (h : 1 < mass w S) : 1 + 1/K ≤ mass w S := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨n,hn⟩ := g.total S
  have ht : k < n := by exact_mod_cast (show (k:ℝ) < n by nlinarith)
  have hr : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n from ht)
  refine (add_le_add_right (one_div_le_one_div_of_le hp hK) _).trans ?_
  rw [←le_sub_iff_add_le',div_le_iff₀ hp]
  linarith

/-- At each split we either save a whole bit via a simultaneous projection
or pay a reduced exponent for every unit of budget consumed. -/
theorem Family.discount {K b : ℝ} (h : Family W w f T) (g : OnGrid w k)
    (hk : 0 < k) (hK : (k:ℝ) ≤ K) (hK' : 1 ≤ K)
    (hb : 11/12 ≤ b) (hb' : b ≤ 1) (h₀ : (1-b)*(2*K+1) ≤ b)
    (hs : Separated w f J) (hf : ∀ i ∈ J, f i ⊆ W) :
    (J.card:ℝ) ≤ (2:ℝ)^(tilted b (left W w f T J)) := by
  have hb₀ : 0 ≤ b := by linarith
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hc : 1 < J.card
    case neg =>
      by_cases he : J.Nonempty
      · have hu : (J.card:ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hc
        refine hu.trans (Real.one_le_rpow (by norm_num) ?_)
        exact (mul_nonneg hb₀ (h.remaining he)).trans (le_max_right _ _)
      simp only [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
      positivity
    let t := left W w f T J
    have price (R : Finset I) (hr : R ⊂ J) (x : ℝ) (hx : 0 ≤ x)
        (ht : left W w f T R ≤ t - x) :
        (R.card:ℝ) ≤ (2:ℝ)^(tilted b t - b*x) :=
      (ih R hr (hs.sub hr.1) (fun i hi => hf i (hr.1 hi))).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (tilted_drop hb₀ hb' hx ht))
    obtain ⟨P,Q,p,hy⟩ := h.oriented hc
    let x := extra W w f J P
    have hx : 1 ≤ x := h.gain p.first
    by_cases hh : J ⊆ P ∪ Q
    · have he := Subset.antisymm (union_subset p.first.sub.1 p.second.sub.1) hh
      rcases eq_or_lt_of_le (h.gain p.second) with he'|hg
      · have he'' := le_antisymm (hy.trans he'.ge) hx
        exact (h.project_bound p he he'' he'.symm hs hf).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _))
      have hp := price P p.first.sub 1 zero_le_one (left_drop p.first hx)
      rw [mul_one] at hp
      have hq := price Q p.second.sub (1+1/K) (by positivity)
        (left_drop p.second (g.jump hk hK hg))
      have ht := card_union_of_disjoint p.apart
      rw [he] at ht
      rw [ht,Nat.cast_add]
      exact (add_le_add hp hq).trans (step_pair hK' hb' h₀)
    obtain ⟨i,hi,ho⟩ := not_subset.mp hh
    obtain ⟨hip,hiq⟩ := not_or.mp (mt mem_union.mpr ho)
    have hx₀ := zero_le_one.trans hx
    have hp := price P p.first.sub x hx₀ (left_drop p.first le_rfl)
    have hq := price Q p.second.sub x hx₀ (left_drop p.second hy)
    refine (h.sides p).trans (discount_strict hb hb' hx hp hq
      (h.loss p hi hip hiq (by positivity) ?_))
    intro R hr
    refine price R (ssubset_trans hr.sub p.second.sub) (x+1) (by positivity) ?_
    rw [←sub_sub]
    exact (h.price_drop hr).trans (sub_le_sub (left_drop p.second hy) le_rfl)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
