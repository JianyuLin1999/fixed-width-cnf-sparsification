import PivotalScale

/-!
# A counterexample to every smaller one-round mean estimate
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


namespace Pivotal
open Shadow
variable {X Z D : Finset V} {c w : ℝ} {f : Finset V → ℝ}

/-- This is an obstruction to bounding the conditional mean, not to the existence of a cover. -/
theorem barrier (hr : 0 < r) (hc : 0 < c) (hb : 0 < b)
    (h : (r:ℝ) < b*((1+c)^r-1)) :
    ∃ (n : ℕ) (p : ℝ), r ≤ n ∧ 0 < p ∧ p ≤ 1/2 ∧ p*c ≤ 1 ∧
      ∀ w : ℝ, 0 ≤ w → w ≤ odds p →
        loss (odds p) (powersetCard r (univ : Finset (Fin n))) univ <
          b*avg (powersetCard r univ) (univ : Finset (Fin n)) (p*c) w := by
  cases r with
  | zero => omega
  | succ k =>
    rw [Nat.cast_succ] at h
    obtain ⟨x,hx,hx',hu⟩ := margin (r:=k+1) (u:=((k:ℝ)+1)/b+1) hc (by
      rw [←lt_sub_iff_add_lt,div_lt_iff₀ hb]
      linarith)
    obtain ⟨p,hp,hp₁,hp₂,h₁,h₂⟩ := choose_time hx hx'
    have hh : (k:ℝ)+1 < b*((1+x)^(k+1)-1) := by
      rw [←lt_sub_iff_add_lt,div_lt_iff₀ hb] at hu
      linarith
    obtain ⟨n,hn,hn₁,hn₂⟩ := ground (by positivity : 0 < p^2) hh
    refine ⟨n,p,hn,hp,hp₁,hp₂,fun w hw hw' => excessive (by simpa)
      hp hw (by positivity : 0 < p^2) (by simpa) hx.le h₁ ?_ hb (by simpa)⟩
    exact (mul_le_mul_of_nonneg_right (add_le_add_left hw' _) hx.le).trans h₂

/-- Global guarantee for the mean of a single random residual cover. -/
def MeanBound (r : ℕ) (c b : ℝ) : Prop :=
  ∀ (n : ℕ) (H : Graph (Fin n)) (W : Finset (Fin n)), ranked H W r →
    ∀ p : ℝ, 0 < p → p ≤ 1 → p*c ≤ 1 →
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ odds p ∧ b*avg H W (p*c) w ≤ loss (odds p) H W

theorem necessary (hr : 0 < r) (hc : 0 < c) (hb : 0 < b) (h : MeanBound r c b) :
    b*((1+c)^r-1) ≤ r := by
  by_contra! hh
  obtain ⟨n,p,_,hp,hp',hp'',hs⟩ := barrier hr hc hb hh
  obtain ⟨w,hw,hw',hu⟩ := h n _ univ (full_rank univ hr) p hp (by linarith) hp''
  exact (hs w hw hw').not_ge hu

end Pivotal

end
end Flagship.Containers.Routing
