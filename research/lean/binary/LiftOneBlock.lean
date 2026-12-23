import LiftSinglePacket

/-!
# All implications to any one other block have few sources
-/
namespace Flagship.Folded
open Finset Filter Function Rate
open scoped Classical Topology
noncomputable section
variable {p K d m n h u r L J a b t w l N M R C : ℕ}
variable {q B δ α ε ρ x : ℝ}
open Binary
variable [Fact p.Prime] {γ : ZMod p}
variable {D : Finset (ZMod p)} {Z : Fin M → Finset (Point p K)} {e : Fin h → Point p K}
variable {A S : Finset (Fin h)} {U : Finset (Fin M)} {i j : Fin m}
variable {f : Fin h → Fin m × Fin h}
variable {W W' : Finset (Fin m → Fin M)} {I : Finset (Fin m)} {Y : Alphabet h M}

theorem Base.one_block (ha : Base Z D e t u a) (hf : Flat I W q)
    (hw : W.Nonempty) (hi : i ∈ I) (hs : Tolls K h M D.card p a t q) (ht : 0 < t)
    (he : Queries (letters D Z e) I W i A f)
    (hS : S ⊆ A) (hj : ∀ v ∈ S, (f v).1 = j) (hn : j ≠ i) :
    t*S.card < 3*h := by
  by_contra! hc
  obtain ⟨U,hU,hu⟩ := ha.packet_rare ht hc (ha.single_packet hf hw hi hs he hS hj)
  obtain ⟨b,hb,hbig⟩ := frequent hf hw hi hU hs.fixed.nn
    (hs.many _ (le_max_left _ _))
  let W' := W.filter fun w => w i = b
  let E := S ∩ letters D Z e b
  have hj' : j ∈ I := by
    by_contra h
    apply hu b hb 0
    intro v hv
    have hv' := (mem_inter.mp hv).1
    exact (h ((hj v hv') ▸ he.free v (hS hv'))).elim
  have hp : (D.card*p)^2 < (supportAt W' j).card := by
    by_contra! h
    have hl := hf.source hs.fixed.nn (show W' ⊆ W from filter_subset _ _) hi
      (fun _ hw => (mem_filter.mp hw).2) (singleton_subset_iff.mpr hj')
      (show i ∉ ({j} : Finset _) from fun h => hn (mem_singleton.mp h).symm)
      (a := (D.card*p)^2) (fun k hk => (mem_singleton.mp hk).symm ▸ h)
    rw [card_singleton,pow_one] at hl
    have hq := hs.fixed.nn
    apply hbig.not_ge
    refine hl.trans ?_
    rw [mul_add,mul_assoc (W.card:ℝ) q,mul_comm q (↑_ * q)]
    exact le_add_of_nonneg_right (by positivity)
  let T := E.image fun v => (f v).2
  have hh : ∀ z ∈ supportAt W' j, T ⊆ letters D Z e z := by
    intro z hz y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨hs',hy'⟩ := mem_inter.mp hv
    have h := he.rescue v (hS hs') w (mem_filter.mp hw).1 (by
      rw [(mem_filter.mp hw).2]
      exact hy')
    unfold knows at h
    rwa [hj _ hs'] at h
  obtain ⟨z,hz⟩ := ha.fit hp hh
  refine hu b hb z ?_
  intro v hv
  exact mem_filter.mpr ⟨(mem_inter.mp hv).1,packet_comm.mpr
    (hz _ (mem_image_of_mem _ hv))⟩

end
end Flagship.Folded
