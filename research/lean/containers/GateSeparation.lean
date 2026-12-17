import GateMultiplicity

/-!
# High-rank examples outside the two earlier hypotheses
-/
namespace Flagship.Containers.Routing
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V] {H A G B : Graph V} {W S I Y C E F U R : Finset V} {v : V}
variable {q p t a e x y b d α β κ δ : ℝ} {k r l n : ℕ}
variable {m i j : ℕ} {X D Z : Finset V} {u : ℝ}

namespace Quota
variable {D : Finset ℕ} {X S Y : Finset (ℕ × ℕ)}

theorem no_tree (k r : ℕ) (hm : 0 < m) :
    ¬TreeModel (rows (range (k+3)) m (k+1)) (range (k+3) ×ˢ range m) r := by
  rintro ⟨P,U,j,hp,_,he⟩
  have hh := tiny hm k (fun X => P (taken k ∪ X)) (by
    intro X hx
    rw [minor,residual_legal hx]
    exact he _ (union_subset (taken_in k hm) (hx.trans (three_in m k))))
  simp only [wedge,union_insert,union_empty] at hh
  exact hp.no_wedge (S:=taken k) (x:=(0,0)) (y:=(1,0)) (z:=(2,0)) hh

theorem cost_of_rows {ι : Type*} {A : Finset ι} {L : ι → Finset (ℕ × ℕ)}
    {Q : ι → Finset (ℕ × ℕ) → Prop} (hm : 0 < m)
    (h : LocalSystem (rows (range (k+3)) m (k+1)) (range (k+3) ×ˢ range m) A L Q n) :
    m ≤ n := by
  have hh := h.sectionAt (taken_in k hm) (three_in m k) (taken_three k m) (taken_legal k hm)
  let v : ℕ × ℕ := (0,0)
  have hv : v ∈ three m := by simp [three,v,hm]
  have hx : line m 1 ⊆ three m := by
    rintro ⟨x,y⟩ he
    simp [line] at he
    simp [three,he];omega
  have h₁ : Legal (minor m k) {v} := by
    rw [restricted k hm (singleton_subset_iff.mpr hv)]
    simp
  have h₂ : Legal (minor m k) (line m 1) := by
    rw [restricted k hm hx]
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (mem_singleton.mp (mem_product.mp hz).1).trans
      (mem_singleton.mp (mem_product.mp hw).1).symm
  have hn (u) (hu : u ∈ line m 1) : ¬Legal (minor m k) {v,u} := by
    rw [restricted k hm (insert_subset hv (singleton_subset_iff.mpr (hx hu)))]
    have h' : u.1 = 1 := mem_singleton.mp (mem_product.mp hu).1
    simp [v,h']
  simpa [line] using star_multiplicity hh hv hx h₁ h₂ hn

theorem separation (k : ℕ) (hm : 0 < m) :
    ∃ (W : Finset (ℕ × ℕ)) (H : Graph (ℕ × ℕ)), ranked H W (k+2) ∧
      (∀ E ∈ H, E.card = k+2) ∧ MatModel H W ∧ (∀ r, ¬TreeModel H W r) ∧
      (∀ (ι : Type) (D : Finset ι) (L : ι → Finset (ℕ × ℕ))
        (Q : ι → Finset (ℕ × ℕ) → Prop) (b : ℕ), LocalSystem H W D L Q b → m ≤ b) :=
  ⟨_,_,rows_rank (range (k+3)) m (k+1),fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).2,
    rows_model _ _ hm,fun r => no_tree k r hm,fun _ _ _ _ _ h => cost_of_rows hm h⟩

end Quota



end
end Flagship.Containers.Routing
