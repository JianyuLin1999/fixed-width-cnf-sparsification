import GateQuota

/-!
# A fixed quota on the number of occupied rows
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

def line (m i : ℕ) := ({i} : Finset ℕ) ×ˢ range m
def free (m i : ℕ) (X : Finset (ℕ × ℕ)) := ∀ v ∈ line m i, v ∉ X
def rows (D : Finset ℕ) (m k : ℕ) :=
  ((D ×ˢ range m).powersetCard (k+1)).filter fun E => (E.image Prod.fst).card = k+1

theorem rows_rank (D : Finset ℕ) (m k : ℕ) :
    ranked (rows D m k) (D ×ˢ range m) (k+1) := by
  intro E he
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_filter.mp he).1
  exact ⟨card_pos.mp (by omega),hs,hc.le⟩

theorem rows_legal (hx : X ⊆ D ×ˢ range m) :
    Legal (rows D m k) X ↔ (X.image Prod.fst).card ≤ k := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨T,_,ht,hc⟩ := exists_subsuperset_card_eq (empty_subset (X.image Prod.fst))
      (by simp : (∅ : Finset ℕ).card ≤ k+1) hh
    have he (i) (hi : i ∈ T) := mem_image.mp (ht hi)
    choose! f hf heq using he
    have hs : T.image f ⊆ X := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact hf _ hi
    have hu : Set.InjOn f (T : Set ℕ) := by
      intro i hi j hj hij
      exact (heq i hi).symm.trans ((congrArg Prod.fst hij).trans (heq j hj))
    apply h (T.image f) _ hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨hs.trans hx,(card_image_of_injOn hu).trans hc⟩,?_⟩
    rw [image_image,show T.image (Prod.fst ∘ f) = T by
      simpa only [image_id] using image_congr (g:=id)
        (f:=Prod.fst ∘ f) (s:=T) (fun i hi => heq i hi),hc]
  intro hh E he hs
  have ht := (mem_filter.mp he).2
  exact Nat.not_succ_le_self k (ht.ge.trans ((card_le_card (image_subset_image hs)).trans hh))

theorem exact_flags (hx : X ⊆ D ×ˢ range m) :
    flags D (free m) X = X.image Prod.fst := by
  ext i
  rw [flags,mem_filter,mem_image]
  constructor
  · rintro ⟨_,hn⟩
    unfold free at hn
    push Not at hn
    obtain ⟨v,hv,hh⟩ := hn
    exact ⟨_,hh,mem_singleton.mp (mem_product.mp hv).1⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨ht,hw⟩ := mem_product.mp (hx hz)
    exact ⟨ht,fun he => he z (mem_product.mpr ⟨mem_singleton_self _,hw⟩) hz⟩

theorem rows_model (D : Finset ℕ) (k : ℕ) (hm : 0 < m) :
    MatModel (rows D m k) (D ×ˢ range m) := by
  refine ⟨circuitGate D (fun A => A.card ≤ k) (free m), D.biUnion (line m),
    MatTree.gate (quota_exchange D k) ?_ Subset.rfl ?_ (fun _ => Iff.rfl),?_⟩
  · intro i _ j _ hn
    refine disjoint_left.mpr fun v hv hw => hn ?_
    exact (mem_singleton.mp (mem_product.mp hv).1).symm.trans
      (mem_singleton.mp (mem_product.mp hw).1)
  · intro i _
    exact (all_missing (show (line m i).Nonempty from
      ⟨(i,0),mem_product.mpr ⟨mem_singleton_self _,mem_range.mpr hm⟩⟩)).mat
  intro X hx
  rw [rows_legal hx,circuitGate,exact_flags hx]

end Quota



end
end Flagship.Containers.Routing
