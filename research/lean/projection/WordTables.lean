import StateCode

/-!
# Counting the ordinary records without multiplicity loss
-/
namespace Robust.Design
open Finset
open scoped Classical
noncomputable section
variable {r d w g l k : ℕ}

def flags (r d w l : ℕ) : Finset (Flags r d w l) :=
  Fintype.piFinset fun _ => (univ : Finset (Finset (Fin l))).erase ∅

theorem flags_iff {b : Flags r d w l} : b ∈ flags r d w l ↔ Total b := by
  simp [flags,Total,nonempty_iff_ne_empty]

theorem flags_card (r d w l : ℕ) :
    (flags r d w l).card = (2^l - 1)^Fintype.card (Hidden r d w) := by
  simp [flags,Fintype.card_piFinset,card_erase_of_mem]

theorem flags_pos (r d w : ℕ) (hl : 0 < l) : 0 < (flags r d w l).card := by
  rw [flags_card]
  exact pow_pos (Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hl.ne')) _

def render (a : Flags r d w l × Plan r d w × Word r g w) := build a.2.1 a.1 a.2.2

def inputs (r d l : ℕ) (s : Finset (Word r g w)) :=
  flags r d w l ×ˢ (plans r d w ×ˢ s)

def table (r d l : ℕ) (s : Finset (Word r g w)) := (inputs r d l s).image render

theorem render_inj (s : Finset (Word r g w)) :
    Set.InjOn (@render r d w g l) ↑(inputs r d l s) := by
  rintro ⟨b,z,x⟩ h ⟨b',z',x'⟩ _ he
  simp only [mem_coe,inputs,mem_product] at h
  obtain ⟨hb,hz,_⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := frame_inj (normal_section z) (flags_iff.mp hb) he
  obtain rfl := normal_inj h₁
  obtain rfl := marks_inj hz h₃
  rw [h₂]

theorem mem_table {Z : Zeros r d g w l} {s : Finset (Word r g w)} :
    Z ∈ table r d l s ↔ ∃ b ∈ flags r d w l, ∃ z ∈ plans r d w, ∃ x ∈ s, build z b x = Z := by
  simp [table,inputs,render,and_assoc]

theorem table_sum (hr : 0 < r) (s : Finset (Word r g w)) (d l : ℕ)
    (f : Finset (Core r d g) → ℝ) :
    ∑ Z ∈ table r d l s, f (label Z) =
      (flags r d w l).card*(∑ z ∈ plans r d w, ∑ x ∈ s, f (active z x)) := by
  rw [table,sum_image (render_inj s),inputs,sum_product]
  conv => rhs; rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro b _
  rw [sum_product]
  refine sum_congr rfl fun z hz => sum_congr rfl fun x _ => ?_
  exact congrArg f (build_labels hr hz b x)

def lifted (r g w : ℕ) : Finset (Word r g w) :=
  univ.image fun a : Fin w → Digit r g => fun i => lift (a i)

theorem lifted_card (r g w : ℕ) : ((lifted r g w).card:ℝ) = size (Digit r g)^w := by
  have hi : Function.Injective (fun a : Fin w → Digit r g => fun i => lift (a i)) :=
    fun _ _ he => funext fun i => lift_inj (congrFun he i)
  rw [lifted,card_image_of_injective _ hi,card_univ]
  simp [size]

theorem full_card (r d g w l : ℕ) :
    ((table r d l (lifted r g w)).card:ℝ) = (flags r d w l).card*normalization r d g w := by
  rw [table,card_image_iff.mpr (render_inj _),inputs,card_product,card_product,
    Nat.cast_mul,Nat.cast_mul,lifted_card,normalization]

end
end Robust.Design
