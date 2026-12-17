import HitBoth

/-!
# Isolating the ordinary clique-factor input from the universality conclusion
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Hit

def coveredLaw (x : ℝ) := Real.exp (-Real.exp (-x))
def missingLaw (x : ℝ) := 1-coveredLaw x

theorem none_law (x : ℝ) : poissonLE (Real.exp (-x)) 0 = coveredLaw x := by
  simp [poissonLE,poissonOne,monoTerm,coveredLaw]

theorem missing_eq (n Δ : ℕ) (p : ℝ) :
    missing n Δ p = 1 - coin (pairs n) p (fun G => mark (isolatedCount Δ G ≤ 0)) := by
  apply eq_sub_of_add_eq
  unfold missing
  rw [←coin_plus]
  have h : (fun G : Host n => mark (¬isolatedCount Δ G ≤ 0) + mark (isolatedCount Δ G ≤ 0)) =
      fun _ => (1:ℝ) := by
    funext G; by_cases he : isolatedCount Δ G ≤ 0 <;> simp [mark,he]
  rw [h,coin_fixed]

theorem missing_limit (hΔ : 2 ≤ Δ) (x : ℝ) :
    Tendsto (fun n => missing n Δ (window n Δ x)) atTop (𝓝 (missingLaw x)) := by
  simpa only [none_law,missing_eq,missingLaw] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub (window_poisson hΔ x 0)

theorem close_below (x : ℝ) (he : 0 < ε) :
    ∃ y, y < x ∧ |missingLaw y - missingLaw x| < ε := by
  have hf : Tendsto missingLaw (𝓝[<] x) (𝓝 (missingLaw x)) :=
    (show Continuous missingLaw by unfold missingLaw coveredLaw; fun_prop).continuousWithinAt
  have hl : ∀ᶠ y in 𝓝[<] x, y < x := self_mem_nhdsWithin
  obtain ⟨y,hy,hh⟩ := (hl.and ((Metric.tendsto_nhds.mp hf) ε he)).exists
  exact ⟨y,hy,by rwa [Real.dist_eq] at hh⟩

/-- Only the ordinary clique factor is used. Its failure is at most the probability
of an uncovered vertex plus a vanishing error, on orders divisible by Δ+1. -/
def FactorInput (Δ : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Δ+1 ∣ n → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    factorFailure n (Δ+1) p ≤ missing n Δ p + ε

theorem deletion_trial (hΔ : 2 ≤ Δ) (hi : FactorInput Δ)
    (ha : 0 < a) (ha' : a < 1) (hxy : x < y) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      factorFailure (n-oneSize n (Δ+1) a) (Δ+1) (window n Δ y) ≤ missingLaw x + ε := by
  have hd : 0 < Δ+1 := by omega
  have hm := leftover ha ha' hd
  filter_upwards [hm.eventually (hi (ε/2) (half_pos he)),window_removed hΔ ha ha' hxy,
    hm.eventually (window_bounds hΔ x),window_bounds hΔ y,
    hm.eventually ((missing_limit hΔ x).eventually_le_const
      (show missingLaw x < missingLaw x+ε/2 by linarith)),chunk_residue ha hd ha']
      with n hf hs hp hq hl ht
  obtain ⟨t,ht⟩ := ht.2
  have hd' : Δ+1 ∣ n-oneSize n (Δ+1) a := ⟨t,by rw [mul_comm]; omega⟩
  have hu := hf hd' _ hp.1 hp.2.2.1
  exact (factor_mono hp.1 hs hq.2.2.1 _ _).trans (by linarith)

end Hit

end
end Flagship.Containers.Routing.Universality.Pivot
