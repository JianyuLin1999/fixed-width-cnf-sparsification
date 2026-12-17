import PinBijection

/-!
# Any cover test realized after completion would have been forbidden
-/
namespace Flagship.Containers.Routing.Universality.Pivot
open Finset Function Filter
open scoped Classical Topology
noncomputable section
variable {n m k i j d b l r t h D Δ s : ℕ} {p q a u x y w z ρ ε α η γ : ℝ}

variable {C A B F G H : Host n} {S T E U W P : Finset (Fin n)} {v w' : Fin n} {J : Host m}
variable {f g : Fin n → Fin m}

open Sprinkle
variable {ω : ℝ}

namespace Pin
variable {Z X Y : Finset (Fin n)} {A₀ B₀ : Finset (Fin m)} {K L M c : ℕ} {Λ Γ : Finset (Host n)} {G₀ : Host n} {e : Fin n → Fin m}

variable {ν : Fin m → Fin r} {ι : Fin r → Fin m} {π : Fin n → Fin r} {o : Fin m} {u₀ : Fin r} {I I' : Finset (Ticket n r)}

theorem avoid (h : Frame Z e ν ι) (he : Set.InjOn e Z) (hm : Z.card + r = m)
    (hj : J ⊆ pairs m) (hz : Disjoint W Z) (hl : Valid Λ)
    (hi : Set.InjOn π W) (h₁ : obeys (pile u₀ (pull univ J ι) W (trial D U (away Z Λ))) π)
    (h₂ : obeys (short u₀ (pull univ J ι) D (W \ U)) π)
    (h₃ : obeys (queue o Z W e ν J (chosen Z D U (touched J Z e Λ))) π)
    (h₄ : obeys (exclude (W \ U) (forbidden J D (Z.image e) ν)) π)
    (hc : C ∈ Λ) (hs : vertices C ⊆ Z ∪ W) : ¬respects C J (complete Z e ι π) := by
  intro ha
  have hi' := h.injection he hz hi
  have hM : Match C J Z e (complete Z e ι π) := by
    refine ⟨hi'.mono ?_,fun _ hv => keep hv _ _ _,ha⟩
    intro v hv
    exact (mem_union.mp hv).elim (fun hu => hs hu) (fun hu => mem_union_left _ hu)
  obtain ⟨hn,hc'⟩ := hl _ hc
  rcases split_test hc hM with hx|hx
  · have hw : vertices C ⊆ W := fun _ hv =>
      (mem_union.mp (hs hv)).resolve_left (disjoint_left.mp (mem_filter.mp hx).2 hv)
    have hy := project_respects hi hz hc' hw ha
    have ht := post_test hn hc' hw hi (short_separates h₂) hy
    obtain ⟨i,hi,hf⟩ := Pivot.blocked (z:=u₀) hy
    exact h₁ i (mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,ht⟩,hw⟩,hi⟩) hf
  have hw : loose C Z ⊆ W := fun _ hv =>
    (mem_union.mp (hs (mem_sdiff.mp hv).1)).resolve_left (mem_sdiff.mp hv).2
  have hz' : Disjoint (W \ U) Z := hz.mono_left sdiff_subset
  have hf := no_near h hz' h₄
  have hy := h.separate he hm hj hz' (short_separates h₂) hf
  have ht := pass_test hn hc' hw hM hy hf
  exact obstruct h (mem_filter.mpr ⟨hx,ht⟩) hw h₃ hM

end Pin

end
end Flagship.Containers.Routing.Universality.Pivot
