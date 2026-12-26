import PivotEraseEvent

/-!
# Every large difference supplies an input record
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

variable [DecidableEq V]

def source (G : Graph V) (d : Record V) := pinned (d.2.2 \ d.2.1) (test G d.2.1 d.2.2)

def target (G : Graph V) (d : Record V) := pinned (d.2.2.erase d.1) (test G d.2.1 d.2.2)

theorem smallest (hx : Legal G X) (hf : F ∈ live G X) :
    ∃ E ∈ G, F ⊆ E ∧ E \ F ⊆ X ∧ valid G F E X := by
  let J := G.filter (fun D => F ⊆ D ∧ D \ F ⊆ X)
  have hj : J.Nonempty := by
    obtain ⟨D,hD,hd⟩ := (lives hf).1
    refine ⟨D,mem_filter.mpr ⟨hD,hd.ge.trans sdiff_subset,?_⟩⟩
    rw [←hd,sdiff_sdiff_self_left]
    exact inter_subset_right
  obtain ⟨E,he,hm⟩ := exists_min_image J (indexOf G) hj
  obtain ⟨he,hfe,heX⟩ := mem_filter.mp he
  refine ⟨E,he,hfe,heX,⟨?_,fun D hd hf' hD => hm D (mem_filter.mpr ⟨hd,hf',hD⟩)⟩⟩
  intro D hd hu
  have hsub : D \ X ⊆ F := by
    intro v hv
    exact (mem_union.mp (hu (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
  have ht : D \ X ∈ tails G X := is_tail.mpr ⟨⟨D,hd,rfl⟩,sdiff_nonempty.mpr (hx D hd)⟩
  have heq := (mem_filter.mp hf).2 _ ht hsub
  exact heq.ge.trans sdiff_subset

theorem record_exists (hr : ranked G W k) (hx : Legal G X) (hf : F ∈ big G k X) :
    ∃ d ∈ records W G k, d.2.1 = F ∧ source G d X = 1 := by
  have hu := big_live hf
  obtain ⟨E,he,hfE,hh,hv⟩ := smallest hx hu
  obtain ⟨i,hi⟩ := (lives hu).2
  have hw := hfE.trans (hr _ he).2.1
  refine ⟨(i,F,E),record_iff.mpr
    ⟨hw hi,hw,he,hi,hfE,(mem_filter.mp hf).2⟩,rfl,?_⟩
  have ht := valid_mono hv (union_subset hh (sdiff_subset (s:=X) (t:=F)))
  change (if E \ F ⊆ X then test G F E X else 0) = 1
  rw [if_pos hh,test,if_pos ht]

theorem pinned_nn (G : Graph V) (F E S X : Finset V) :
    0 ≤ pinned S (test G F E) X := by
  unfold pinned test
  split_ifs <;> norm_num

end
end Flagship.Containers.Routing.Erasure
