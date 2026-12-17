import AnchorWhole

/-!
# Range charges for possibly disconnected restrictions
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

variable {K L M c : ℕ} {X Y Z : Finset (Fin n)} {e e' : Fin n → Fin n}
variable {R Q : Finset (Fin n → Fin n)} {o v' r' t' : Fin n}

theorem capAt_mul (hd : Disjoint (vertices A) (vertices B)) (ha : A ⊆ pairs n)
    (Δ : ℕ) (W : Finset (Fin n)) (ω p : ℝ) :
    capAt Δ W (A ∪ B) ω p = capAt Δ W A ω p * capAt Δ W B ω p := by
  have h : Disjoint (vertices A \ W) (vertices B \ W) := hd.mono sdiff_subset sdiff_subset
  unfold capAt shapeMass
  rw [union_vertices,card_union_of_disjoint hd,union_sdiff_distrib,card_union_of_disjoint h,
    card_union_of_disjoint (no_common hd ha),pow_add,pow_add,pow_add]
  ring

theorem Anchors.trace_count (ha : Anchors H G X W e ω p) (hr : R ⊆ permits W e C H)
    (hn : 0 < n) (hp : 0 < p) (hu : 1 ≤ ω)
    (hh : H ⊆ pairs n) (hd : Deg H Δ) (hs : Sufficient H ω p)
    (hg : Disjoint C G) (hc : C ⊆ pairs n) (hw : Parts C k) (z : Fin n) :
    ((traces z (vertices C) R).card:ℝ) ≤ capAt Δ W C ω p ∧
    ∀ v ∈ vertices C, ∀ t, remote W e C H t → (∀ f ∈ R, f v = t) →
      (n:ℝ) * (traces z (vertices C) R).card ≤ capAt Δ W C ω p := by
  induction hw with
  | one h => exact ha.one_count hr hn hp hu hh hd hs hg hc h z
  | @join A B i j _ _ h ih ij =>
    obtain ⟨hx,hy⟩ := union_subset_iff.mp hc
    obtain ⟨a₁,a₂⟩ := ih (permits.sub hr subset_union_left) (hg.mono_left subset_union_left) hx
    obtain ⟨b₁,b₂⟩ := ij (permits.sub hr subset_union_right) (hg.mono_left subset_union_right) hy
    rw [union_vertices,capAt_mul h hx]
    have h' : ((traces z (vertices A ∪ vertices B) R).card:ℝ) ≤
        (traces z (vertices A) R).card * ((traces z (vertices B) R).card:ℝ) := by
      exact_mod_cast trace_union z (vertices A) (vertices B) R
    have h₀ := capAt_nn hu hp Δ W A
    refine ⟨h'.trans (mul_le_mul a₁ b₁ (by positivity) h₀),?_⟩
    intro v hv t ht hf
    refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg n)).trans ?_
    rcases mem_union.mp hv with hv|hv
    · rw [←mul_assoc]
      exact mul_le_mul (a₂ v hv t (ht.sub subset_union_left) hf) b₁ (by positivity) h₀
    rw [mul_left_comm]
    exact mul_le_mul a₁ (b₂ v hv t (ht.sub subset_union_right) hf) (by positivity) h₀

def sightings (z : Fin n) (W : Finset (Fin n)) (e : Fin n → Fin n) (C H : Host n) :=
  traces z (vertices C) (permits W e C H)

theorem Anchors.trace_range (ha : Anchors H G X W e ω p)
    (hn : 0 < n) (hp : 0 < p) (hu : 1 ≤ ω)
    (hh : H ⊆ pairs n) (hd : Deg H Δ) (hs : Sufficient H ω p)
    (hg : Disjoint C G) (hc : C ⊆ pairs n) (hw : Parts C k)
    (z : Fin n) (ht : remote W e C H o) :
    (n:ℝ)*((sightings z W e C H).filter (fun f => o ∈ (vertices C).image f)).card ≤
      (vertices C).card * capAt Δ W C ω p := by
  let R := fun v => (permits W e C H).filter (fun f => f v = o)
  let T := fun v => traces z (vertices C) (R v)
  have h₀ : (sightings z W e C H).filter (fun f => o ∈ (vertices C).image f) ⊆
      (vertices C).biUnion T := by
    intro g hg
    obtain ⟨hg,ho⟩ := mem_filter.mp hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    obtain ⟨v,hv,he⟩ := mem_image.mp ho
    rw [cut_at hv] at he
    exact mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,he⟩,rfl⟩⟩
  have h₁ (v) (hv : v ∈ vertices C) : (n:ℝ)*(T v).card ≤ capAt Δ W C ω p :=
    (ha.trace_count (show R v ⊆ _ from filter_subset ..) hn hp hu hh hd hs hg hc hw z).2
      v hv o ht (fun _ hf => (mem_filter.mp hf).2)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((card_le_card h₀).trans card_biUnion_le))
    (Nat.cast_nonneg n)).trans ?_
  rw [Nat.cast_sum,Finset.mul_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h₁

end
end Flagship.Containers.Routing.Universality.Pivot
