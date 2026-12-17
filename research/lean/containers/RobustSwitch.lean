import CubeUnion

/-!
# The Park–Pham switch on the legal part of the cube
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}


variable {h s m j : ℕ} {X D Z : Finset V} {u : ℝ}

def bill (q : ℝ) (G : Graph V) := Fragments.price (fun _ => q) G

omit [DecidableEq V] in
theorem bill_sum (q : ℝ) (G : Graph V) : bill q G = ∑ E ∈ G, q^E.card := by
  simp [bill,Fragments.price]

omit [DecidableEq V] in
theorem bill_none (q : ℝ) : bill q (∅ : Graph V) = 0 := by simp [bill_sum]

omit [DecidableEq V] in
theorem bill_pos (hq : 0 ≤ q) (G : Graph V) : 0 ≤ bill q G := by
  rw [bill_sum]
  exact sum_nonneg fun _ _ => by positivity

def Far (H : Graph V) (h : ℕ) (X : Finset V) : Prop := ∀ E ∈ H, h ≤ (E \ X).card

theorem far_legal (hh : 0 < h) (hx : Far H h X) : Legal H X := by
  intro E he
  exact sdiff_nonempty.mp (card_pos.mp (hh.trans_le (hx E he)))

theorem far_mono (hx : Far H h Y) (hxy : X ⊆ Y) : Far H h X :=
  fun E he => (hx E he).trans (card_le_card (sdiff_subset_sdiff Subset.rfl hxy))

def found (H : Graph V) (Y : Finset V) : Finset V :=
  if h : (induced H Y).Nonempty then h.choose else ∅

theorem found_size (hr : ∀ E ∈ H, E.card ≤ r) (Y : Finset V) : (found H Y).card ≤ r := by
  unfold found
  split
  next h => exact hr _ (mem_filter.mp h.choose_spec).1
  next => simp

theorem finds (hx : Legal H X) (hf : F ∈ live H X) :
    F ⊆ found H (X ∪ F) := by
  obtain ⟨⟨D,hd,h⟩,_⟩ := lives hf
  have hn : (induced H (X ∪ F)).Nonempty :=
    ⟨D,mem_filter.mpr ⟨hd,cut.mp h.subset⟩⟩
  rw [found,dif_pos hn]
  obtain ⟨he,hu⟩ := mem_filter.mp hn.choose_spec
  have hs := (mem_filter.mp hf).2 _ (is_tail.mpr
    ⟨⟨_,he,rfl⟩, sdiff_nonempty.mpr (hx _ he)⟩) (cut.mpr hu)
  exact hs.symm.subset.trans sdiff_subset

theorem atom_move (hq : 0 ≤ q) (ht : 1024*q ≤ t)
    (hxf : Disjoint X F) (hf : s ≤ F.card) :
    t^X.card * q^F.card ≤ t^(X ∪ F).card * (1/2:ℝ)^(10*s) := by
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  have hq' : q ≤ t * (1/2:ℝ)^10 := by norm_num; linarith
  rw [card_union_of_disjoint hxf,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (t * (1/2:ℝ)^10)^F.card := pow_le_pow_left₀ hq hq' _
    _ = t^F.card * (1/2:ℝ)^(10*F.card) := by rw [mul_pow,pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.mul_le_mul_left _ hf)) (by positivity)

end
end Flagship.Containers.Routing
