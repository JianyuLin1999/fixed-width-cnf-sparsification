import SplitPrior

/-!
# Three unit charges for a cyclic arrangement of rows
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {k m n h r : ℕ}
variable {d C : ℝ}
variable {f : I → Finset V} {P Q J R₀ : Finset I} {i j : I}
variable {A₀ B₀ S₀ : Finset I} {k₀ : I} {M₀ : ℝ}

def share (W : Finset V) (f : I → Finset V) (R : Finset I) (i : I) :=
  core W f R \ f i

theorem share_apart (hi : i ∈ Q) :
    Disjoint (share W f P i) (share W f Q j) :=
  disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv).2 (core_in hi (mem_sdiff.mp hv').1)

theorem share_in (hi : i ∈ J) (hs : S₀ ⊆ P) :
    share W f P i ⊆ pool W f J S₀ := by
  intro v hv
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨core_anti hs hv,fun hu => hn (core_in hi hu)⟩

theorem Family.cyclic_gain (h : Family W w f T)
    (hp : RowAt f J P) (ha : RowAt f J A₀) (hb : RowAt f J B₀)
    (hi : i ∈ P) (hi' : i ∉ A₀) (hj : j ∈ A₀) (hj' : j ∉ B₀)
    (hk : k₀ ∈ B₀) (hk' : k₀ ∉ P)
    (sp : S₀ ⊆ P) (sa : S₀ ⊆ A₀) (sb : S₀ ⊆ B₀) :
    3 ≤ extra W w f J S₀ := by
  let X := share W f A₀ i
  let Y := share W f B₀ j
  let Z := share W f P k₀
  have hd : Disjoint X Y := (share_apart hj).symm
  have he : Disjoint (X ∪ Y) Z :=
    disjoint_union_left.mpr ⟨share_apart hi,(share_apart hk).symm⟩
  have hl : mass w (X ∪ Y ∪ Z) ≤ extra W w f J S₀ := h.mono
    (union_subset (union_subset (share_in (hp.sub.1 hi) sa) (share_in (ha.sub.1 hj) sb))
      (share_in (hb.sub.1 hk) sp))
  unfold mass at hl
  rw [sum_union he,sum_union hd] at hl
  change mass w X + mass w Y + mass w Z ≤ _ at hl
  have hx : 1 ≤ mass w X := h.charge ha (hp.sub.1 hi) hi'
  have hy : 1 ≤ mass w Y := h.charge hb (ha.sub.1 hj) hj'
  have hz : 1 ≤ mass w Z := h.charge hp (hb.sub.1 hk) hk'
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
