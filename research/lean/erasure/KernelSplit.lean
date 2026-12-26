import VaryMove

/-!
# A split into two colors with overlapping supports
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

structure Split (p a b : ℝ) : Prop where
  fst : 0 < a
  fst_lt : a < 1
  snd : 0 < b
  snd_lt : b < 1
  total : p = a+(1-a)*b

theorem Split.rem (hp : p < 1) (ha : 0 < a) (ha' : a < p) :
    Split p a (remProb p a) :=
  ⟨ha,ha'.trans hp,rem_pos ha' hp,rem_lt ha' hp,rem_add (ha'.trans hp) p⟩

theorem Split.explicit (hs : Split p a b) : remProb p a = b := by
  rw [remProb,hs.total,add_sub_cancel_left,mul_div_cancel_left₀ _ (sub_pos.mpr hs.fst_lt).ne']

theorem Split.gap (hs : Split p a b) : a < p := by
  rw [hs.total]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hs.fst_lt) hs.snd)

def redRate (b : ℝ) := eighth*(1-b)/(1-b*eighth)

theorem Split.den (hs : Split p a b) : 0 < 1-b*eighth :=
  sub_pos.mpr ((mul_rate hs.snd e_lt).trans hs.snd_lt)

theorem Split.gamma_pos (hs : Split p a b) : 0 < redRate b :=
  div_pos (mul_pos e_pos (sub_pos.mpr hs.snd_lt)) hs.den

theorem Split.gamma_le (hs : Split p a b) : redRate b ≤ 1/8 := by
  rw [redRate,div_le_iff₀ hs.den]
  unfold eighth
  linarith [hs.snd]

theorem Split.survive (hs : Split p a b) :
    p*eighth = a*redRate b+(1-a*redRate b)*(b*eighth) := by
  have he : redRate b * (1-b*eighth) = eighth*(1-b) :=
    div_mul_cancel₀ _ hs.den.ne'
  rw [hs.total]
  linear_combination -a*he

variable [DecidableEq V]

def blue (W : Finset V) (b : ℝ) (f : Finset V → ℝ) (X : Finset V) :=
  unitize W b (fun Y => f (X ∪ Y))

theorem Split.margin (hs : Split p a b) (hf : Density W p f) :
    Density W a (Erasure.margin W b f) :=
  hf.margin hs.fst hs.fst_lt hs.snd hs.snd_lt hs.total

theorem Split.blue (hs : Split p a b) (hf : Density W p f) (hx : X ⊆ W)
    (hh : 0 < Erasure.margin W b f X) : Density W b (Erasure.blue W b f X) :=
  normal hs.snd hs.snd_lt (fun _ hy => hf.nn _ (union_subset hx hy)) hh

end
end Flagship.Containers.Routing.Erasure
