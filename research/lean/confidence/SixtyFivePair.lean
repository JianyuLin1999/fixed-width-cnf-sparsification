import SixtyFiveStrict
import SplitFiveCharge

/-!
# Antipodes and the traces that separate them
-/

namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {A B C D J K L P Q R S X Y : Finset I} {i j k : I}

/-- Every point of a four-set below price three has a partner with which
it occurs on no proper trace. -/
theorem Family.four_antipode (a : Family W w f T) (ho : ∀ i, Pure H W w T (f i))
    (hs : Separated w f A) (he : A.card = 4) (hz : left W w f T A < 3)
    (hi : i ∈ A) : ∃ j ∈ A, j ≠ i ∧ ∀ R, RowAt f A R → i ∈ R → j ∉ R := by
  by_contra! h
  have two (j) (hj : j ∈ A) (hne : j ≠ i) : RowAt f A {i,j} := by
    obtain ⟨R,hr,hi',hj'⟩ := h j hj hne
    have hu : R.card ≤ 2 := by
      by_contra! ht
      linarith only [hz,a.price_drop hr,a.three_strict ho (hs.sub hr.sub.1) ht]
    have eq : ({i,j} : Finset I) = R := eq_of_subset_of_card_le
      (insert_subset hi' (singleton_subset_iff.mpr hj')) (by rwa [card_pair hne.symm])
    rwa [eq]
  obtain ⟨x,y,z,hxy,hxz,hyz,hu⟩ := card_eq_three.mp
    (show (A.erase i).card = 3 by rw [card_erase_of_mem hi,he])
  have ht (j) (hj : j ∈ ({x,y,z} : Finset I)) := mem_erase.mp (hu.symm ▸ hj : j ∈ A.erase i)
  obtain ⟨hxi,hx⟩ := ht x (by simp)
  obtain ⟨hyi,hy⟩ := ht y (by simp)
  obtain ⟨hzi,hz'⟩ := ht z (by simp)
  have h₁ := a.cyclic_gain (two x hx hxi) (two y hy hyi) (two z hz' hzi)
    (i:=x) (j:=y) (k₀:=z) (S₀:={i}) (by simp) (by simp [hxi,hxy])
    (by simp) (by simp [hyi,hyz]) (by simp) (by simp [hzi,hxz.symm])
    (by simp) (by simp) (by simp)
  have h₂ := a.remaining (singleton_nonempty i)
  have h₃ := extra_add (W:=W) (w:=w) (f:=f) (singleton_subset_iff.mpr hi)
  unfold left at hz h₂
  linarith only [hz,h₁,h₂,h₃]

/-- A different row of cost below two that meets A and does not contain
it must separate any such pair. -/
theorem Family.split_antipode (a : Family W w f T)
    (ha : A ⊆ J) (hi : i ∈ A) (hj : j ∈ A)
    (hn : ∀ R, RowAt f A R → i ∈ R → j ∉ R)
    (hb : RowAt f J B) (hx : extra W w f J B < 2)
    (hu : (A ∩ B).Nonempty) (ht : ¬ A ⊆ B) :
    i ∈ B ↔ j ∉ B := by
  have hr := hb.tri_trace ha (card_pos.mpr hu)
    (card_lt_card ⟨inter_subset_left,fun h => ht (h.trans inter_subset_right)⟩)
  refine ⟨fun h h' => hn _ hr (mem_inter.mpr ⟨hi,h⟩) (mem_inter.mpr ⟨hj,h'⟩),fun h => ?_⟩
  by_contra hi'
  obtain ⟨k,hk,hk'⟩ := show ∃ k ∈ A, k ∈ B from by simpa [Finset.Nonempty] using hu
  have hc := a.shared_charge hb hk' (ha hi) (ha hj) hi' h
  have he : ((f k \ f i) \ f j).Nonempty := by
    by_contra! h₀
    rw [h₀,mass,sum_empty] at hc
    linarith only [hx,hc]
  obtain ⟨v,hv⟩ := he
  obtain ⟨hvi,hvj⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hvi⟩ := mem_sdiff.mp hvi
  have hi'' : i ∈ omissions f A v := mem_omissions.mpr ⟨hi,hvi⟩
  have hv' : RowAt f A (omissions f A v) :=
    ⟨⟨filter_subset _ _,fun t => (mem_omissions.mp (t hk)).2 hv⟩,⟨i,hi''⟩,v,rfl⟩
  exact hn _ hv' hi'' (mem_omissions.mpr ⟨hj,hvj⟩)

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
