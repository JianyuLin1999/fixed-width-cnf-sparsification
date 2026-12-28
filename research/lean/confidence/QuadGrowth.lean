import QuadOutside
import QuadPairForce

/-!
# Growth forced by a full cube in a largest omission row
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S : Finset I} {p k l : I}
variable {K D E : Finset (Finset I)} {i j r : I} {v₀ : V}
variable {n : ℕ} {u₀ : V}

/-- A full cube in a largest row and a light disjoint pool leave at
most one row's worth of room for the cube and all exterior labels.
The hypotheses refer to the unit family, not to a particular level. -/
theorem FaceRows.exterior_size (d : FaceRows f R K n) (a : Family W w f T)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hm : ∀ S, RowAt f J S → S.card ≤ P.card) (hr : R ⊆ P)
    (hz : left W w f T J < left W w f T R + 3)
    (hx : left W w f T R + extra W w f J Q < n + 2) :
    J.card + 2^n ≤ 2 * P.card + Q.card := by
  let X := J \ (P ∪ Q)
  have hh : X.card + (P ∪ Q).card = J.card :=
    card_sdiff_add_card_eq_card (union_subset hp.sub.1 hq.sub.1)
  rw [card_union_of_disjoint hd] at hh
  have hw := d.size
  by_cases he : X.Nonempty
  · have hs : R ⊆ J \ Q := fun _ h =>
      mem_sdiff.mpr ⟨hp.sub.1 (hr h),disjoint_left.mp hd (hr h)⟩
    have ext (k) (hk : k ∈ X) : ∃ S, RowAt f J S ∧ Disjoint Q S ∧ R ⊆ S ∧ k ∈ S :=
      d.force_extension a hq hs (mem_sdiff.mpr ⟨(mem_sdiff.mp hk).1,fun t =>
        (mem_sdiff.mp hk).2 (by
          rcases mem_union.mp t with h|h
          · exact mem_union_right _ h
          exact mem_union_left _ (hr h))⟩)
        hx
    obtain ⟨k,hk⟩ := he
    obtain ⟨S,hs,_,hrs,hks⟩ := ext k hk
    have ht : X ⊆ S := by
      intro i hi
      by_contra h
      obtain ⟨D,hd',_,hrd,hid⟩ := ext i hi
      have hdP : ¬ D ⊆ P := fun t => (mem_sdiff.mp hi).2 (mem_union_left _ (t hid))
      have hn' : ¬ P ⊆ D := fun t =>
        hdP (eq_of_subset_of_card_le t (hm D hd')).symm.subset
      have he : ¬ D ⊆ S := fun t => h (t hid)
      have hsd : ¬ S ⊆ P := fun t => (mem_sdiff.mp hk).2 (mem_union_left _ (t hks))
      obtain ⟨x,hx₁,hx₂⟩ := not_subset.mp hn'
      obtain ⟨y,hy₁,hy₂⟩ := not_subset.mp he
      obtain ⟨z,hz₁,hz₂⟩ := not_subset.mp hsd
      have hg := a.cyclic_gain hp hd' hs hx₁ hx₂ hy₁ hy₂ hz₁ hz₂ hr hrd hrs
      have ha := extra_add (W:=W) (w:=w) (f:=f) (hr.trans hp.sub.1)
      unfold left at hz
      linarith only [hg,ha,hz]
    have hle := (card_le_card (union_subset hrs ht)).trans (hm S hs)
    rw [card_union_of_disjoint (show Disjoint R X from disjoint_left.mpr fun _ h t =>
      (mem_sdiff.mp t).2 (mem_union_left _ (hr h)))] at hle
    omega
  have := card_le_card hr
  rw [not_nonempty_iff_eq_empty.mp he,card_empty] at hh
  omega

/-- In particular a full cube trace on the side of higher pool cost
forces the largest row size to be at least (|J| + 2^n) / 3. -/
theorem FaceRows.large_side (d : FaceRows f R K n) (a : Family W w f T)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hm : ∀ S, RowAt f J S → S.card ≤ P.card) (hr : RowAt f P R)
    (hz : left W w f T J < n + 3)
    (hx : extra W w f J Q ≤ extra W w f J P) :
    J.card + 2^n ≤ 3 * P.card := by
  obtain ⟨k,hk⟩ := hq.ne
  obtain ⟨i,_,hy⟩ := d.exterior_bound a k
    (fun h => disjoint_left.mp hd (hr.sub.1 h) hk)
  have h₀ : 0 ≤ mass w ((living W f R).filter fun v => i ∈ omissions f R v ∧ v ∉ f k) := by
    simpa [mass] using a.mono (empty_subset
      ((living W f R).filter fun v => i ∈ omissions f R v ∧ v ∉ f k))
  have h := d.exterior_size a hp hq hd hm hr.sub.1 (by linarith only [hz,h₀,hy])
    (by linarith only [hz,a.price_drop hr,left_drop (T:=T) hp hx])
  have := hm Q hq
  omega

theorem FaceRows.eight_forces_fourteen (d : FaceRows f R K 3) (a : Family W w f T)
    (hp : RowAt f J P) (hq : RowAt f J Q) (hd : Disjoint P Q)
    (hm : ∀ S, RowAt f J S → S.card ≤ P.card) (hr : RowAt f P R)
    (hz : left W w f T J < 6) (hx : extra W w f J Q ≤ extra W w f J P)
    (hn : J.card = 33) : 14 ≤ P.card := by
  have h := d.large_side a hp hq hd hm hr (by norm_num; exact hz) hx
  omega

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
