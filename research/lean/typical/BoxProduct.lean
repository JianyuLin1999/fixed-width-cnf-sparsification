import BoxLaw

/-!
# Product laws and transport by finite-dimensional moments
-/
namespace Typical.Boxes
open Finset Filter Function
open scoped Classical Topology
noncomputable section
variable {I J K U V W X Y Z A B C D : Type} {k n s m b r u v d h l : ℕ}
variable {p q a c x y z t L M N H R δ ε η γ β θ : ℝ}
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]


namespace Law
variable [DecidableEq I]

def pi (μ : I → Law X) : Law (I → X) :=
  ⟨fun x => ∏ i, (μ i).mass (x i),fun x => prod_nonneg (fun i _ => (μ i).nn _), by
    rw [←Fintype.prod_sum (κ:=fun _ : I => X) (fun i => (μ i).mass)]
    simp [Law.total]⟩

theorem factors (μ : I → Law X) (f : I → X → ℝ) :
    (pi μ).E (fun x => ∏ i, f i (x i)) = ∏ i, (μ i).E (f i) := by
  simp only [E,pi,←Finset.prod_mul_distrib]
  rw [Fintype.prod_sum (κ:=fun _ : I => X) (fun i y => (μ i).mass y * f i y)]

theorem on_set (μ : I → Law X) (s : Finset I) (f : I → X → ℝ) :
    (pi μ).E (fun x => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, (μ i).E (f i) := by
  have h := factors μ (fun i x => if i ∈ s then f i x else 1)
  simp only [prod_ite,prod_const_one,mul_one,filter_mem_eq_inter,univ_inter] at h
  rw [h]
  trans ∏ i, if i ∈ s then (μ i).E (f i) else 1
  · exact prod_congr rfl (fun i _ => by by_cases hi : i ∈ s <;> simp [hi])
  simp

theorem one (μ : I → Law X) (i : I) (f : X → ℝ) :
    (pi μ).E (fun x => f (x i)) = (μ i).E f := by
  simpa using on_set μ {i} (fun _ => f)

theorem two (μ : I → Law X) {i j : I} (hne : i ≠ j) (f g : X → ℝ) :
    (pi μ).E (fun x => f (x i) * g (x j)) = (μ i).E f * (μ j).E g := by
  simpa [hne,Ne.symm hne] using on_set μ {i,j} (fun k => if k = i then f else g)

def iid (μ : Law X) (I : Type) [Fintype I] [DecidableEq I] := pi (fun _ : I => μ)

theorem same (μ : Law X) (s : Finset I) (f : X → ℝ) :
    (μ.iid I).E (fun x => ∏ i ∈ s, f (x i)) = μ.E f ^ s.card := by
  simpa [iid] using on_set (fun _ : I => μ) s (fun _ => f)

def Carries (μ : Law X) (e : X → Y) (ν : Law Y) :=
  ∀ f : Y → ℝ, μ.E (fun x => f (e x)) = ν.E f

theorem Carries.comp {μ : Law X} {ν : Law Y} {κ : Law Z} {e : X → Y} {g : Y → Z}
    (he : μ.Carries e ν) (hg : ν.Carries g κ) :
    μ.Carries (fun x => g (e x)) κ :=
  fun f => (he (fun y => f (g y))).trans (hg f)

omit [Fintype X] [DecidableEq I] in
theorem eq_prod (x y : I → X) : flag (x = y) = ∏ i, flag (x i = y i) := by
  by_cases h : x = y
  · simp [h]
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
  exact (no h).trans (prod_eq_zero (mem_univ i) (no hi)).symm

theorem carries_by_points {μ : Law X} {ν : Law Y} {e : X → Y}
    (he : ∀ y, μ.E (fun x => flag (e x = y)) = ν.E (fun z => flag (z = y))) :
    μ.Carries e ν := by
  intro f
  have aux : ∀ z, f z = ∑ y, f y * flag (z = y) := by intro; simp [flag]
  calc
    _ = μ.E (fun x => ∑ y, f y * flag (e x = y)) := μ.eq (fun _ => aux _)
    _ = ν.E (fun z => ∑ y, f y * flag (z = y)) := by
      rw [μ.sum _ (fun y x => f y * flag (e x = y)),ν.sum _ (fun y z => f y * flag (z = y))]
      simp only [Law.mul,he]
    _ = _ := ν.eq (fun _ => (aux _).symm)

theorem carries_prod {μ : Law X} {ν : I → Law Y} {e : X → I → Y}
    (he : ∀ f : I → Y → ℝ, μ.E (fun x => ∏ i, f i (e x i)) = ∏ i, (ν i).E (f i)) :
    μ.Carries e (pi ν) := by
  apply carries_by_points
  intro y
  simp only [eq_prod]
  exact (he (fun i z => flag (z = y i))).trans (factors ν _).symm

end Law

end
end Typical.Boxes
