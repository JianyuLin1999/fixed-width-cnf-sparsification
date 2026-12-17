import QueryPrices

/-!
# Scarcity of local implications and shared remote targets
-/
namespace Flagship.Binary
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {n m k r h a b d l u t s M N K T : ℕ} {p q ε ρ δ α β x y C D R : ℝ}
variable {B : ℝ} {W Z : Finset (Fin m → Fin M)} {I J L : Finset (Fin m)} {Y : Alphabet h M}


variable {i : Fin m} {A : Finset (Fin h)} {f : Fin h → Fin m × Fin h}

structure Queries (Y : Alphabet h M) (I : Finset (Fin m)) (W : Finset (Fin m → Fin M))
    (i : Fin m) (A : Finset (Fin h)) (f : Fin h → Fin m × Fin h) : Prop where
  free : ∀ v ∈ A, (f v).1 ∈ I
  distinct : ∀ v ∈ A, f v ≠ (i,v)
  rescue : ∀ v ∈ A, ∀ w ∈ W, v ∈ Y (w i) → knows Y w (f v)

theorem Flat.hit_list (hf : Flat I W q) (hw : W.Nonempty) (hi : i ∈ I)
    (hq : 0 ≤ q) {U : Finset (Fin M)} {l : ℕ}
    (hc : U.card ≤ l) (hp : q*l < 1) : ∃ w ∈ W, w i ∉ U := by
  by_contra! h
  have hs : W ⊆ unitsAt W i U := fun w hw => mem_filter.mpr ⟨hw,h w hw⟩
  have hl := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hs)
  have ha := (hl.trans (hf.count hi U)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hc) (by positivity))
  have hb := mul_lt_mul_of_pos_left hp (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hw))
  linarith only [ha,hb]

theorem Queries.local_small (he : Queries Y I W i A f) (hf : Flat I W q) (hw : W.Nonempty)
    (hi : i ∈ I) (hy : Regular Y N a ρ) (hs : Slack h M N a T q) :
    (((A.filter (fun v => (f v).1 = i)).card : ℝ)) < ρ*h := by
  let D := A.filter fun v => (f v).1 = i
  by_contra! hlarge
  let P := fun v => univ.filter (fun z => v ∈ Y z ∧ (f v).2 ∈ Y z)
  have hp : ∀ v ∈ D, (P v).card ≤ N := by
    intro v hv
    obtain ⟨ha,hv⟩ := mem_filter.mp hv
    have hn : v ≠ (f v).2 := fun hh => he.distinct v ha (Prod.ext hv hh.symm)
    have hh := hy.pair _ _ hn
    rw [← freq_card] at hh
    exact hh
  have hd : D.card ≤ h := (card_le_univ D).trans_eq (Fintype.card_fin _)
  have hbad : (avoids Y D ∪ D.biUnion P).card ≤ 4*h + h*N :=
    (card_union_le _ _).trans (Nat.add_le_add (hy.avoid_bound hlarge)
      ((card_biUnion_le_card_mul D P N hp).trans (Nat.mul_le_mul_right _ hd)))
  have hl : q*((4*h+h*N:ℕ):ℝ) < 1 := by exact_mod_cast hs.local_fee
  obtain ⟨w,hW,hn⟩ := hf.hit_list hw hi hs.nn hbad hl
  have hnd : ¬Disjoint D (Y (w i)) := fun hh =>
    hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  obtain ⟨v,hv,hz⟩ := not_disjoint_iff.mp hnd
  obtain ⟨hvA,hvi⟩ := mem_filter.mp hv
  have hh := he.rescue v hvA w hW hz
  unfold knows at hh
  rw [hvi] at hh
  exact hn (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hz,hh⟩⟩))

theorem Queries.fiber_small (he : Queries Y I W i A f) (hf : Flat I W q) (hw : W.Nonempty)
    (hi : i ∈ I) (hy : Regular Y N a ρ) (hs : Slack h M N a T q)
    (hp : 0 < ρ*h) (y : Fin m × Fin h) :
    ((A.filter (fun v => f v = y)).card : ℝ) < ρ*h := by
  let D := A.filter fun v => f v = y
  by_contra! hlarge
  have hd : 0 < D.card := Nat.cast_pos.mp (hp.trans_le hlarge)
  obtain ⟨v,hv⟩ := card_pos.mp hd
  have hj := he.free v (mem_filter.mp hv).1
  rw [(mem_filter.mp hv).2] at hj
  have hcov : W ⊆ unitsAt W i (avoids Y D) ∪ W.filter (fun w => y.2 ∈ Y (w y.1)) := by
    intro w hw
    by_cases ha : Disjoint D (Y (w i))
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
    obtain ⟨u,hu,hy⟩ := not_disjoint_iff.mp ha
    have hb := he.rescue u (mem_filter.mp hu).1 w hw hy
    rw [(mem_filter.mp hu).2] at hb
    exact mem_union_right _ (mem_filter.mpr ⟨hw,hb⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hcov).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu
  have hq := hs.nn
  have ha := (hf.count hi (avoids Y D)).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (hy.avoid_bound hlarge)) (by positivity))
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha
  have hb := hf.member_bound hy hj y.2
  have hu' := mul_lt_mul_of_pos_left hs.reuse (Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hw))
  linarith only [hu,ha,hb,hu']

end
end Flagship.Binary
