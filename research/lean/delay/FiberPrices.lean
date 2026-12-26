import FiberStep

/-!
# Two prices and an unrestricted family of shared inputs
-/
namespace Flagship.Containers.Routing.Fibers
open Finset Function Fragments Real
open Vertex
open Erasure (IdealOn Inside)
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R A : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w M T u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

def mesh (k : ℕ) := (1/2:ℝ)^k

theorem mesh_pos (k : ℕ) : 0 < mesh k := by unfold mesh; positivity
theorem mesh_anti {j k : ℕ} (h : j ≤ k) : mesh k ≤ mesh j :=
  pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h

theorem mesh_half (hk : 1 ≤ k) : mesh k ≤ 1/2 := by
  simpa [mesh] using mesh_anti hk

theorem mesh_match (k : ℕ) (a : ℝ) :
    mesh k ^ 4*a*16^k = a ∧ ((128^k : ℕ):ℝ)*(mesh k)^7 = 1 ∧
    (4:ℝ)^k*((128^k : ℕ):ℝ) = 1/(mesh k)^9 := by
  unfold mesh
  push_cast
  rw [pow_right_comm _ k 4,pow_right_comm _ k 7,pow_right_comm _ k 9]
  rw [mul_right_comm _ a,←mul_pow,←mul_pow,←mul_pow,one_div ((_ ^ (9:ℕ)) ^ k),←inv_pow]
  norm_num

theorem two_prices (hr : ranked H (A ∪ B) r) (hd : Disjoint B A) (hk : IdealOn B K)
    (hq : 0 < q) (hh : Erasure.scale r*q ≤ p) (hp : p < 1)
    (hn : 1 ≤ k) (hm : 0 ≤ M)
    (hf : ∀ Y ∈ K, exp (-M) ≤ chance A p H Y) (hT : 0 ≤ T)
    (hc : Vertex.Lower (tagCost A q ((mesh k)^6*q)) T H) :
    (1-2*mesh k)*p*(T/((mesh k)^6*q)) ≤ loss B K p + M/(mesh k)^9 := by
  have he := mesh_pos k
  have hu := mesh_half hn
  have hp₀ := (mul_pos (Erasure.scale_pos r) hq).trans_le hh
  obtain ⟨h₁,h₂,h₃⟩ := mesh_match k p
  have hd' := recurse (D:=loss B K) hp₀ he (show 0 ≤ T/((mesh k)^6*q) by positivity)
    (show 0 ≤ ((128^k : ℕ):ℝ)*M by positivity)
    (fun _ h h' => loss_nn hk h (h'.trans_lt hp))
    (fun _ hl hy => step hr hd hk hq hh hp he hu h₂ hl hy hf hT hc) k h₁.le le_rfl
  rw [show (1/2:ℝ)^k = mesh k from rfl] at hd'
  have heq := congrArg (fun z => z*M) h₃
  simp only [div_eq_mul_inv] at heq hd' ⊢
  linarith only [hd',heq,show 0 ≤ ((128^k : ℕ):ℝ)*M by positivity]

end
end Flagship.Containers.Routing.Fibers
