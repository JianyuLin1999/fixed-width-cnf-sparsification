import EraseReverse
import EraseLinear

/-!
# Transferring decreasing tests under a bounded density change
-/
namespace Flagship.Containers.Routing.Erasure
open Finset Function Fragments Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {I : Type v} {J : Finset I}
variable {H G K : Graph V} {W X Y Z U S F E B R : Finset V} {i : V}
variable {f g h l : Finset V → ℝ} {a b c d p q P t s x y z w u₀ α β γ ρ ℓ δ η : ℝ}
variable {j k r m n : ℕ}

theorem weighted_square (hw : 0 ≤ w) (hw' : w ≤ 1) (hx : 0 < x) (a : ℝ) :
    (2*a)*w ≤ w*x+a^2*x⁻¹ := by
  rw [←div_eq_mul_inv,←sub_le_iff_le_add',le_div_iff₀ hx]
  nlinarith only [mul_nonneg hw (sq_nonneg (x-a)),mul_nonneg (sub_nonneg.mpr hw') (sq_nonneg a)]

theorem positive_transfer (hf : Density W p f) (hb : 0 < β) (hb' : β < 1)
    (hc : Contract W p f β) (hh : Good W h)
    (hg : ∀ X ⊆ W, 0 < f X → 0 ≤ g X ∧ g X ≤ 1) :
    (ex W p f g)^2 * ex W p f h ≤ ex W p f (fun X => g X * avg X (retain β) h) := by
  have hi := reverse_thinning hf hb hb' hc hh
  have hn := hf.positive (g:=h) (fun X hx _ => hh.1 X hx)
  let a := ex W p f g * ex W p f h
  have he := hf.le (g:=fun X => (2*a)*g X)
    (h:=fun X => g X * avg X (retain β) h + a^2 * (avg X (retain β) h)⁻¹)
    (fun X hx hfx => weighted_square (hg X hx hfx).1 (hg X hx hfx).2
      (avg_pos (retain_pos hb) (retain_lt hb hb') (hh.restrict hx).1) _)
  rw [ex_scale,ex_plus,ex_scale] at he
  have hm := mul_le_mul_of_nonneg_left hi
    (mul_nonneg (sq_nonneg (ex W p f g)) hn.le)
  unfold a at he
  linarith only [he,hm]

def Decreases (W : Finset V) (h : Finset V → ℝ) :=
  (∀ X ⊆ W, 0 ≤ h X) ∧ ∀ X Y, X ⊆ Y → Y ⊆ W → h Y ≤ h X

theorem transfer (hf : Density W p f) (hb : 0 < β) (hb' : β < 1)
    (hc : Contract W p f β) (hh : Decreases W h)
    (hg : ∀ X ⊆ W, 0 < f X → 0 ≤ g X ∧ g X ≤ 1) :
    (ex W p f g)^2 * ex W p f h ≤ ex W p f (fun X => g X * avg X (retain β) h) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have he := positive_transfer hf hb hb' hc
    (h:=fun X => h X + ε)
    ⟨fun X hx => add_pos_of_nonneg_of_pos (hh.1 X hx) hε,
      fun X Y hxy hy => add_le_add_left (hh.2 _ _ hxy hy) _⟩ hg
  simp only [avg_plus,avg_const,mul_add,ex_plus,hf.const,ex_mul] at he
  have hd := hf.upper (g:=g) (fun X hx hm => (hg X hx hm).2)
  linarith only [he,mul_le_mul_of_nonneg_right hd hε.le,
    mul_nonneg (sq_nonneg (ex W p f g)) hε.le]

end
end Flagship.Containers.Routing.Erasure
