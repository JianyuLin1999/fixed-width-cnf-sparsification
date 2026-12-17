import LatentDigit
import LocalUniform

/-!
# Unrestricted words on intact blocks and legal words on damaged blocks
-/
namespace Robust.Explicit
open Finset
open scoped Classical
noncomputable section
variable {I V X : Type} {d r k g w : ℕ}

open Flagship.Projected.Slots
open Robust.Design
variable {l : ℕ}


abbrev Digits (k g w : ℕ) := Fin w → Digit k g
abbrev Seed (k d g w l : ℕ) := Flags k d w l × Plan k d w × Digits k g w
abbrev Mode (k d g w l : ℕ) := Seed k d g w l ⊕ Zeros k d g w l

def seeds (k d g w l : ℕ) : Finset (Seed k d g w l) :=
  flags k d w l ×ˢ (plans k d w ×ˢ univ)

def wordsOf (y : Digits k g w) (a : Masks (Fin w) k) : Word k g w :=
  fun i => reveal (y i) (a i)

theorem word_rule (hk : 0 < k) (hg : 1 ≤ g) (w : ℕ) :
    Renders univ (fun _ => (digitFee k g)^w)
      (fun _ => wt (pay g)) wordsOf (univ : Finset (Word k g w)) := by
  have hc {α : Type} [Fintype α] : copiesOf (Fin w) (univ : Finset α) = univ := by
    ext; simp
  have h := (reveal_rule hk hg).product (Fin w)
  simpa only [hc,prod_const,card_univ,Fintype.card_fin,wt,wordsOf] using! h

def assemble (m : Seed k d g w l) (a : Masks (Fin w) k) :=
  build m.2.1 m.1 (wordsOf m.2.2 a)

theorem frame_rule (hk : 0 < k) (hg : 1 ≤ g) (d w l : ℕ) :
    Renders (seeds k d g w l) (fun _ => (digitFee k g)^w)
      (fun _ => wt (pay g)) assemble (intact k d g w l) := by
  intro Z
  let G := fun u : Zeros k d g w l => if u = Z then (1:ℝ) else 0
  have h (b : Flags k d w l) (z : Plan k d w) :=
    (word_rule hk hg w).test (fun x => G (build z b x))
  have he : (if Z ∈ intact k d g w l then (1:ℝ) else 0) =
      ∑ u ∈ intact k d g w l, G u := by simp [G]
  rw [he,intact,table,sum_image (render_inj _),inputs,rule,seeds,sum_product,sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_product,sum_product]
  refine sum_congr rfl fun z _ => ?_
  simpa only [G,mul_ite,mul_one,mul_zero,assemble,render] using! h b z

def wounds (k d g w l : ℕ) :=
  (spoiled k d g w l k).filter fun Z => label Z = ∅

def extended (k d g w l : ℕ) := intact k d g w l ∪ wounds k d g w l

def solutions (k d g w l : ℕ) := (bases k d g w l k).filter fun Z => label Z = ∅

theorem solutions_sub : solutions k d g w l ⊆ extended k d g w l := by
  intro Z h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  rw [extended,mem_union]
  exact or_iff_not_imp_left.mpr fun he => mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₁,he⟩,h₂⟩

def modes (k d g w l : ℕ) := (seeds k d g w l).disjSum (wounds k d g w l)

def fee : Mode k d g w l → ℝ
  | .inl _ => (digitFee k g)^w
  | .inr _ => 1

def output : Mode k d g w l → Masks (Fin w) k → Zeros k d g w l
  | .inl m => assemble m
  | .inr Z => fun _ => Z

def activeFee : Mode k d g w l → Masks (Fin w) k → ℝ
  | .inl _ => wt (pay g)
  | .inr _ => wt (legal g)

theorem fee_nn (m : Mode k d g w l) : 0 ≤ fee m := by
  cases m <;> simp only [fee,digitFee,norm] <;> positivity

theorem mode_rule (hk : 0 < k) (hg : 1 ≤ g) (d w l : ℕ) :
    Renders (modes k d g w l) fee activeFee output (extended k d g w l) := by
  intro Z
  have h := frame_rule hk hg d w l Z
  rw [rule,modes,sum_disjSum]
  unfold rule at h
  have hx (x : Zeros k d g w l) :
      (∑ y : Masks (Fin w) k, if x = Z then wt (legal g) y else 0) =
      if x = Z then (1:ℝ) else 0 := by
    by_cases h' : x = Z <;> simp [h',norm_slots (legal_total hk g)]
  simp only [fee,activeFee,output,one_mul]
  dsimp only at h
  erw [h,sum_congr (s₁:=wounds k d g w l) rfl (fun x _ => hx x)]
  by_cases hl : Z ∈ intact k d g w l
  · have hn : Z ∉ wounds k d g w l := fun hx =>
      (mem_sdiff.mp (mem_filter.mp hx).1).2 hl
    simp [hl,hn,extended]
  simp [hl,extended]

end
end Robust.Explicit
