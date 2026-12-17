import StarIntegral

/-!
# Products of finite latent-variable representations
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}


variable {Y Z : Type} [Fintype Y] [DecidableEq Z] {Ω : Finset X} {μ : X → ℝ}
    {ν : X → Y → ℝ} {F : X → Y → Z} {T : Finset Z}

def rule (Ω : Finset X) (μ : X → ℝ) (ν : X → Y → ℝ) (F : X → Y → Z) (z : Z) :=
  ∑ x ∈ Ω, μ x * ∑ y, if F x y = z then ν x y else 0

def Renders (Ω : Finset X) (μ : X → ℝ) (ν : X → Y → ℝ) (F : X → Y → Z) (T : Finset Z) :=
  ∀ z, rule Ω μ ν F z = if z ∈ T then 1 else 0

theorem Renders.test [Fintype Z] (h : Renders Ω μ ν F T) (G : Z → ℝ) :
    (∑ x ∈ Ω, μ x * ∑ y, ν x y * G (F x y)) = ∑ z ∈ T, G z := by
  have hh : ∑ z, rule Ω μ ν F z * G z = ∑ z ∈ T, G z := by
    unfold Renders at h
    simp_rw [h,ite_mul,one_mul,zero_mul,← sum_filter]
    simp
  rw [← hh]
  simp only [rule,sum_mul,mul_assoc]
  rw [sum_comm (s:=univ) (t:=Ω)]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,sum_comm]
  simp [ite_mul]

def copiesOf (I : Type) [Fintype I] [DecidableEq I] (Ω : Finset X) :=
  Fintype.piFinset fun _ : I => Ω

@[simp] theorem mem_copiesOf [Fintype I] [DecidableEq I] {x : I → X} :
    x ∈ copiesOf I Ω ↔ ∀ i, x i ∈ Ω := by simp [copiesOf]

theorem rule_prod [Fintype I] [DecidableEq I] (z : I → Z) :
    rule (copiesOf I Ω) (fun x => ∏ i, μ (x i))
      (fun x (y : I → Y) => ∏ i, ν (x i) (y i))
      (fun x y i => F (x i) (y i)) z = ∏ i, rule Ω μ ν F (z i) := by
  unfold rule copiesOf
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro x _
  rw [prod_mul_distrib,Fintype.prod_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  simp only [Fintype.prod_ite_zero,funext_iff]

theorem Renders.product (h : Renders Ω μ ν F T) (I : Type) [Fintype I] [DecidableEq I] :
    Renders (copiesOf I Ω) (fun x => ∏ i, μ (x i))
      (fun x (y : I → Y) => ∏ i, ν (x i) (y i))
      (fun x y i => F (x i) (y i)) (copiesOf I T) := by
  intro z
  rw [rule_prod]
  unfold Renders at h
  simp only [h,Fintype.prod_boole,mem_copiesOf]

end
end Robust.Explicit
