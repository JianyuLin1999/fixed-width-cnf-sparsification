import OverlapBalance

/-!
# A generating inequality for maximum multiplicity
-/
namespace Flagship.Binary.Multiplicity
open Finset Function Rate
open scoped Classical
noncomputable section
variable {b t s n h m i j k : ℕ} {L p q x y ρ : ℝ}
variable {F G : CNF (t*b)} {c : Clause (t*b)}
variable {u v : Fin t} {a d e : Fin b}
variable {z : Word t b} {w : Pattern t b} {A : Assignment (t*b)}
variable {P : Finset (Fin (t*b))} {J : Finset (Fin t)}
variable {C : Fin m → CNF (t*b)}

theorem all_volume (x y : ℝ) (t b : ℕ) :
    ∑ w : Pattern t b, volume x y w = (b*x+2*y)^t := by
  simp only [volume,weight,←prod_mul_distrib]
  rw [← Fintype.prod_sum (fun _ : Fin t => fun o : Option (Fin b) => mass x y o * mult o)]
  simp [Fintype.sum_option,mass,mult]
  ring

theorem Scheme.lower (h : Scheme C s) (hl : Bounded C L) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (b:ℝ)^t * (x^(t-s)*(x+y)^s) ≤ L * (b*x+2*y)^t := by
  have h₁ := sum_le_sum (s:=univ) (fun z _ => h.credit hx hy z)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow] at h₁
  have h₂ := sum_le_sum (s:=univ) (fun w _ => hl.debit hx hy w)
  rw [←mul_sum,all_volume] at h₂
  rw [sum_comm] at h₁ h₂
  refine h₁.trans (le_trans (le_of_eq ?_) h₂)
  exact sum_congr rfl fun _ _ => sum_comm

theorem Scheme.normal (h : Scheme C s) (hl : Bounded C L)
    (hb : 0 < b) (hx : 0 ≤ x) (hy : x ≤ y) :
    x^(t-s)*y^s ≤ L * ((1-2/b)*x + (2/b)*y)^t := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (b:ℝ)^t)
  have hd := h.lower hl hx (sub_nonneg.mpr hy)
  rw [add_sub_cancel] at hd
  refine hd.trans_eq ?_
  rw [mul_left_comm, ←mul_pow]
  congr 2
  field_simp
  ring

theorem Scheme.endpoint (h : Scheme C t) (hl : Bounded C L) :
    (b:ℝ)^t ≤ L * 2^t := by
  simpa using h.lower hl (x:=0) (y:=1) (by norm_num) (by norm_num)

end
end Flagship.Binary.Multiplicity
