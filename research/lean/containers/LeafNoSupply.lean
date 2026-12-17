import LeafBarrier
import LeafWitness

/-!
# Counterexamples past both cutoffs of the uniform supply hypothesis
-/
namespace Flagship.Containers.Routing.Leaves
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {H A B : Graph V}
variable {h k m n r s : ℕ} {d b x z p q t : ℝ}

def Failure (s k : ℕ) (b d x t : ℝ) : Prop :=
  ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ 0 < (1:ℝ)/m ∧ (1:ℝ)/m < t ∧
    x < (↑(n*(s+1) : ℕ) : ℝ) ∧
    ranked (garden s n m) univ (s+1) ∧
    (∀ E ∈ garden s n m, E.card = s+1) ∧
    (Heavy (1/m) (↑(n*(s+1) : ℕ)) (garden s n m) ∧
      ∃ G, Covers G (garden s n m) ∧ bill (1/m) G = ↑(n*(s+1) : ℕ)) ∧
    Certificate (1/m) (garden s n m) univ (n*(s+1)) (2*s+1) ∧
    (∀ h : ℕ, 0 < h → (↑(n*(s+1) : ℕ) : ℝ) ≤ b*h →
      ¬ Certificate (d*(1/m)) (garden s n m) univ h k) ∧
    ¬ Supply (Point s n m) (s+1) k (1/m) d b x

theorem fails (hb : 0 < b) (hd : 0 < d)
    (hl : width b d * ((k:ℝ)+1) ≤ s) (x : ℝ) (ht : 0 < t) :
    Failure s k b d x t := by
  have hs : 0 < s := by
    have hw : 0 < width b d := by unfold width; positivity
    exact_mod_cast lt_of_lt_of_le (show (0:ℝ) < width b d * ((k:ℝ)+1) by positivity) hl
  obtain ⟨m,hm⟩ := exists_nat_gt (1/t)
  have hm' : 0 < m := by exact_mod_cast (lt_trans (show (0:ℝ) < 1/t by positivity) hm)
  have hmp : (1:ℝ)/m < t := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < m),mul_comm]
    exact (div_lt_iff₀ ht).mp hm
  obtain ⟨n,hn⟩ := exists_nat_gt (max x 0)
  have hn' : 0 < n := by exact_mod_cast (max_lt_iff.mp hn).2
  have hx : x < (↑(n*(s+1) : ℕ) : ℝ) := by
    push_cast
    nlinarith [(max_lt_iff.mp hn).1,show 0 ≤ (n:ℝ)*s by positivity]
  have hr := level s n m
  have hh := cost_lower hs n hm'
  have no (h : ℕ) (h₀ : 0 < h) (hy : (↑(n*(s+1) : ℕ) : ℝ) ≤ b*h)
      (hc : Certificate (d*(1/m)) (garden s n m) univ h k) : False :=
    (obstruction h₀ hm' hd hb hy hc).not_ge hl
  refine ⟨n,m,hn',hm',by positivity,hmp,hx,hr,fun _ => uniform,cost_exact hs n hm',
    reaches hs hn' hm',no,?_⟩
  intro ha
  obtain ⟨h,h₀,hy,hc⟩ := ha _ _ hr _ hx.le (by positivity) hh
  exact no h h₀ hy hc

/-- Uniformity over the ground type is essential. Both thresholds may depend on rank. -/
def UniformSupply (r k : ℕ) (b d : ℝ) : Prop :=
  ∃ x t : ℝ, 0 < t ∧ ∀ q : ℝ, 0 < q → q < t → ∀ (V : Type) [DecidableEq V] [Fintype V],
    Supply V r k q d b x

theorem linear (hb : 0 < b) (hd : 0 < d) (hu : UniformSupply (s+1) k b d) :
    (s:ℝ) < 2*(1+8*d*b)*((k:ℝ)+1) := by
  by_contra! hl
  obtain ⟨x,t,ht,h⟩ := hu
  obtain ⟨n,m,_,_,hq,hm,_,_,_,_,_,_,h'⟩ := fails hb hd hl x ht
  exact h' (h _ hq hm _)

end
end Flagship.Containers.Routing.Leaves
