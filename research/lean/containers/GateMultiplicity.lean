import GateMinor

/-!
# A star with legal leaves forces many local matroids at its center
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}


variable {C' : Finset V} {P : Finset V → Prop} {f : V → ℕ}
         {ι : Type*} {D : Finset ι} {L : ι → Finset V} {Q : ι → Finset V → Prop}
         {b₀ : ℕ}

variable {u₀ : V}

private theorem must_share (h : LocalSystem H W D L Q b₀)
    (h₁ : Legal H {v}) (h₂ : Legal H {u₀})
    (hv : v ∈ W) (hu : u₀ ∈ W) (hn : ¬ Legal H {v,u₀}) :
    ∃ i ∈ D, v ∈ L i ∧ u₀ ∈ L i ∧ ¬ Q i {v,u₀} := by
  have hs := h.iff_legal _ (insert_subset hv (singleton_subset_iff.mpr hu))
  have hh : ¬∀ i ∈ D, Q i ({v,u₀} ∩ L i) := mt hs.mpr hn
  push Not at hh
  obtain ⟨i,hi,hh⟩ := hh
  have hv' : v ∈ L i := by
    by_contra hl
    have he : ({v,u₀} ∩ L i) = {u₀} ∩ L i := by
      ext w
      by_cases hw : w = v <;> simp [hw,hl]
    rw [he] at hh
    exact hh ((h.iff_legal _ (singleton_subset_iff.mpr hu)).mp h₂ i hi)
  have hu' : u₀ ∈ L i := by
    by_contra hl
    have he : ({v,u₀} ∩ L i) = {v} ∩ L i := by
      ext w
      by_cases hw : w = u₀ <;> simp [hw,hl]
    rw [he] at hh
    exact hh ((h.iff_legal _ (singleton_subset_iff.mpr hv)).mp h₁ i hi)
  rw [inter_eq_left.mpr (insert_subset hv' (singleton_subset_iff.mpr hu'))] at hh
  exact ⟨i,hi,hv',hu',hh⟩

theorem star_multiplicity (h : LocalSystem H W D L Q b₀)
    (hv : v ∈ W) (hx : X ⊆ W) (hl : Legal H {v}) (he : Legal H X)
    (hn : ∀ u ∈ X, ¬Legal H {v,u}) : X.card ≤ b₀ := by
  have hh (u) (hu : u ∈ X) := must_share h hl
    (show Legal H {u} from fun E hm hs => he E hm (hs.trans (singleton_subset_iff.mpr hu)))
    hv (hx hu) (hn u hu)
  by_cases h0 : X.Nonempty
  · obtain ⟨u,hu⟩ := h0
    obtain ⟨j,-⟩ := hh u hu
    let _ : Nonempty ι := ⟨j⟩
    choose! f hf hf' hx' hf'' using hh
    refine le_trans (card_le_card_of_injOn f (t:=D.filter fun j => v ∈ L j) ?_ ?_) (h.load v)
    · exact fun w hw => mem_filter.mpr ⟨hf _ hw,hf' _ hw⟩
    intro y hy z hz hyz
    by_contra hne
    have hv' := hf' _ hy
    have hx₁ := hx' _ hy
    have hx₂ : z ∈ L (f y) := hyz.symm ▸ hx' _ hz
    have h₁ := (h.iff_legal _ (singleton_subset_iff.mpr hv)).mp hl (f y) (hf _ hy)
    rw [inter_eq_left.mpr (singleton_subset_iff.mpr hv')] at h₁
    have h₂ := (h.iff_legal X hx).mp he (f y) (hf _ hy)
    have hs := insert_subset hx₁ (singleton_subset_iff.mpr hx₂)
    have hr := (h.system _ (hf _ hy)).down (inter_subset_inter
        (insert_subset hy (singleton_subset_iff.mpr hz)) (Subset.rfl (s:=L (f y)))) inter_subset_right h₂
    rw [inter_eq_left.mpr hs] at hr
    obtain ⟨w,hw,_,hh⟩ := (h.system _ (hf _ hy)).grow
      (singleton_subset_iff.mpr hv') hs h₁ hr (by rw [card_singleton,card_pair hne];omega)
    rw [pair_comm] at hh
    rcases mem_insert.mp hw with rfl|hh'
    · exact hf'' _ hy hh
    rw [mem_singleton.mp hh',hyz] at hh
    exact hf'' _ hz hh
  rw [not_nonempty_iff_eq_empty.mp h0,card_empty]
  exact Nat.zero_le _



end
end Flagship.Containers.Routing
