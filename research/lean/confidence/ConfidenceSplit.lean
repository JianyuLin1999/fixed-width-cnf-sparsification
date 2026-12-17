import ConfidenceCondition

/-!
# A transfer principle from a smaller exponential rate at higher prices
-/
namespace Flagship.Containers.Routing.Precision
open Finset Function Fragments Profile Pivotal
open scoped Classical
noncomputable section
variable {V I J : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq J]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v : V}
variable {w : V → ℝ} {f g : Finset V → ℝ} {a b c t u q p x y z δ L r₀ T : ℝ}
variable {i j k d m n l h r : ℕ} {π : V → I} {P : I → V → Prop}
variable {s M B₀ C ε α β : ℝ} {w' : V → ℝ} {P : Graph V → Prop}

def Envelope (W : Finset V) (w : V → ℝ) (k : ℕ) (t b x : ℝ) :=
  ∀ U ⊆ W, ∀ A, ranked A U k → ∀ y, 0 ≤ y → y ≤ 1 →
    Costly A (fun v => b*w v) y → survive A U w t ≤ Real.exp (-(x*y))

omit [DecidableEq V] in
theorem null (h : ∅ ∈ H) (U : Finset V) (w : V → ℝ) (t : ℝ) :
    survive H U w t = 0 := by
  have he : okay H = fun _ => 0 := by
    ext X
    exact if_neg (fun h₁ : Legal H X => h₁ ∅ h (empty_subset _))
  rw [survive,he,Profile.fixed]

theorem split_bound (hr : ranked H W k) (hw : ∀ v, 0 < w v) (ht : 0 ≤ t)
    (hb : 1 ≤ b) (hp : Envelope W w k t b x)
    (hg : Covers G H) (ho : Costly H (fun v => b*w v) (Fragments.price (fun v => b*w v) G))
    (s : ℝ) (hs : s = ∑ v ∈ sites G W, w v)
    (a : ℝ) (ha : a = Fragments.price w (G \ singles (sites G W))) :
    survive H W w t ≤ Real.exp (-(t*s)) * Real.exp (-(x*min (b^2*a) 1)) +
      (1-Real.exp (-(t*s))) * Real.exp (-x) := by
  subst s a
  apply mixture hw ht (sites_in _ _)
  · apply hp _ sdiff_subset _ (outside_rank hr _) _
      (le_min (mul_nonneg (sq_nonneg _) (nn hw _)) zero_le_one) (min_le_right _ _)
    intro A hA
    exact (min_le_left _ _).trans (raised hw hb hr.base hg ho A hA)
  intro v hv
  by_cases he : ∅ ∈ branch H (sites G W) v
  · rw [null he]; exact (Real.exp_pos _).le
  have hw' (u) := mul_pos (show 0 < b by linarith) (hw u)
  simpa only [mul_one] using hp _ sdiff_subset _ (branch_rank hr he) 1 zero_le_one le_rfl
    (private_cost hw' hg ho hv)

omit [DecidableEq V] in
theorem rescale (W : Finset V) (H : Graph V) (w : V → ℝ) (t : ℝ) (hb : 0 < b) :
    survive H W (fun v => b*w v) (t/b) = survive H W w t := by
  unfold survive mean
  rw [←mul_sum,←mul_assoc,div_mul_cancel₀ t hb.ne']
  simp only [Profile.line,←mul_assoc,div_mul_cancel₀ t hb.ne']

end
end Flagship.Containers.Routing.Precision
