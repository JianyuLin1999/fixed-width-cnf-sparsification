import PacketFees

/-!
# Pay once for every distinct target
-/
namespace Flagship.Folded
open Finset Filter Function Polynomial
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w : ℕ}


variable [Fact p.Prime] {γ : ZMod p}

open Binary
variable {M R : ℕ} {D : Finset (ZMod p)}
  {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
  {A : Finset (Fin h)} {U : Finset (Fin M)}

variable {f : Fin h → Fin m × Fin h} {i : Fin m}

variable {q : ℝ} {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)}
  {Y : Alphabet h M} {F G N : ℕ} {b₀ : Fin M}

theorem Base.cost (ha : Base Z D e t u a) (hf : Flat I W q)
    (T : Finset (Fin m × Fin h)) (ht : ∀ y ∈ T, y.1 ∈ I) :
    (((W.filter fun w => ∃ y ∈ T, knows (letters D Z e) w y).card):ℝ)
      ≤ W.card*q*((T.card*(D.card*p*a):ℕ):ℝ) := by
  let P := fun y : Fin m × Fin h => W.filter fun w => y.2 ∈ letters D Z e (w y.1)
  have hh : (W.filter fun w => ∃ y ∈ T, knows (letters D Z e) w y) ⊆ T.biUnion P := by
    intro w hw
    obtain ⟨hw,y,hy,h⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hw,h⟩⟩
  have hl := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans card_biUnion_le)
  rw [Nat.cast_sum] at hl
  refine hl.trans ((sum_le_sum (g := fun _ => W.card*q*((D.card*p*a:ℕ):ℝ))
    (fun y hy => ha.member_bound hf (ht y hy) y.2)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  push_cast
  ring

theorem Base.shared (ha : Base Z D e t u a) (hf : Flat I W q) (hw : W.Nonempty)
    (hi : i ∈ I) (hs : Fees K h M D.card p a R q)
    (he : Queries (letters D Z e) I W i A f) {S : Finset (Fin h)}
    (hS : S ⊆ A) (hc : h ≤ t*S.card) (hd : (S.image f).card ≤ R*p) :
    False := by
  let Y := letters D Z e
  let L := W.filter fun w => ∃ y ∈ S.image f, knows Y w y
  have ht : ∀ y ∈ S.image f, y.1 ∈ I := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact he.free v (hS hv)
  have hh : W ⊆ unitsAt W i (avoids Y S) ∪ L := by
    intro w hw'
    by_cases h : Disjoint S (Y (w i))
    · exact mem_union_left _ (mem_filter.mpr ⟨hw',mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    obtain ⟨v,hv,hz⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_filter.mpr
      ⟨hw',f v,mem_image_of_mem _ hv,he.rescue v (hS hv) w hw' hz⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu
  have hq := hs.nn
  have ha' := (hf.count hi (avoids Y S)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (ha.avoid hc)) (by positivity))
  have hb := (ha.cost hf _ ht).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right (D.card*p*a) hd)) (by positivity))
  have hv := mul_lt_mul_of_pos_left hs.shared
    (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hw))
  rw [Nat.cast_add] at hv
  linarith only [hu,ha',hb,hv]

theorem Base.no_internal (ha : Base Z D e t u a) (hf : Flat I W q) (hw : W.Nonempty)
    (hi : i ∈ I) (hs : Fees K h M D.card p a R q)
    (he : Queries (letters D Z e) I W i A f) :
    t*(A.filter (fun v => (f v).1 = i)).card < h := by
  by_contra! hc
  let S := A.filter (fun v => (f v).1 = i)
  have hn : ∀ v ∈ S, v ≠ (f v).2 := fun v hv hv' =>
    he.distinct v (mem_filter.mp hv).1 (Prod.ext (mem_filter.mp hv).2 hv'.symm)
  have hf' := ha.internal (U := supportAt W i) hc hn (by
    intro b hb v hv hv'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    have h := he.rescue v (mem_filter.mp hv).1 w hw hv'
    unfold knows at h
    rwa [(mem_filter.mp hv).2] at h)
  obtain ⟨w,hw,hn⟩ := hf.hit_list hw hi hs.nn hf' hs.internal
  exact hn (mem_image_of_mem _ hw)


end
end Flagship.Folded
