import SpectrumFirst

/-!
# An explicit price neighborhood of one at every rank
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

structure Margin (r : ℕ) (δ : ℝ) : Prop where
  pos : 0 < δ
  size : ((r:ℝ)+1)^2*δ ≤ 1/256

theorem margin (r : ℕ) : Margin r (1 / (256*((r:ℝ)+1)^2)) := by
  constructor
  · positivity
  exact le_of_eq (by field_simp)

theorem Margin.smaller (hd : Margin r δ) (hm : m ≤ r) : Margin m δ := by
  refine ⟨hd.pos,le_trans (mul_le_mul_of_nonneg_right ?_ hd.pos.le) hd.size⟩
  gcongr

theorem Margin.small (hd : Margin r δ) : δ ≤ 1/256 := by
  simpa using (hd.smaller (Nat.zero_le _)).size

theorem Margin.linear (hd : Margin r δ) (hm : m ≤ r+1) : (m:ℝ)*δ ≤ 1/256 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hd.pos.le) hd.size
  have h : (m:ℝ) ≤ r+1 := by exact_mod_cast hm
  nlinarith [Nat.cast_nonneg (α:=ℝ) r]

theorem Margin.shared [Fintype I] (hd : Margin r δ) (hw : ∀ v, 0 < w v)
    (hn : Fintype.card I ≤ r+1) (W : Finset V) {f : I → Finset V}
    (h : ∀ i j, i ≠ j → mass w (f i ∩ f j) ≤ 80*δ) :
    mass w (twice W f univ) ≤ 1/4 := by
  have h₁ := double_bound hw W univ f h
  rw [card_univ] at h₁
  have hn' : (Fintype.card I:ℝ) ≤ r+1 := by exact_mod_cast hn
  have h₂ : (Fintype.card I:ℝ)*((Fintype.card I:ℝ)-1) ≤ ((r:ℝ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hd.pos.le,hd.size]

end
end Flagship.Containers.Routing.Precision.Spectrum
