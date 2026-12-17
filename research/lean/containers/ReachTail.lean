import ReachPrice

/-!
# Exponential bounds for genuine Bernoulli sampling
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


namespace Reach


theorem full_tail (hj : 10 ≤ j) (hn : Near H L) (hs : Ready L j l q)
    (hr : ∀ E ∈ H, E ⊆ W ∧ E.card ≤ r) (hr' : 1 ≤ r) (hl : min r (2^j) < 2^l)
    (hq : 0 < q) (hp : scale j l * q ≤ p) (hp' : p ≤ 1)
    (hw : Heavy q y H) :
    coin W p (okay H) ≤ Real.exp (-(p*y/(4*q))) := by
  by_cases he : ∅ ∈ H
  · have hz : okay H = fun _ => 0 := by
      funext X
      exact if_neg (fun hh => hh ∅ he (empty_subset _))
    simpa [hz,coin] using (Real.exp_pos (-(p*y/(4*q)))).le
  have hh : ranked H W r :=
    fun E h => ⟨nonempty_iff_ne_empty.mpr (fun he' => he (he' ▸ h)),hr E h⟩
  obtain ⟨G,hg,hc⟩ := price hj hn hs hh hr' hl hq hp hp'
  have hp₀ : 0 ≤ p := le_trans (by unfold scale; positivity) hp
  apply (probability_bound hp₀ hp' hh.base).trans
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact (div_le_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_left
    (hw G hg) hp₀).trans (hc.trans_eq (by ring)))

theorem density_tail (hj : 10 ≤ j) (hn : Near H L) (hs : Ready L j l q)
    (hr : ranked H W r) (hr' : 1 ≤ r) (hl : min r (2^j) < 2^l)
    (hq : 0 < q) (hp : scale j l * q ≤ p) (hp' : p ≤ 1)
    (hw : Heavy q (4*δ*q*W.card) H) :
    coin W p (okay H) ≤ Real.exp (-(δ*p*W.card)) := by
  refine (full_tail hj hn hs (fun E h => (hr E h).2) hr' hl hq hp hp' hw).trans_eq ?_
  congr 2
  field_simp

end Reach
end Sprinkle

end
end Flagship.Containers.Routing
