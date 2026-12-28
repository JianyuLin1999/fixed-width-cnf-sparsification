import SeventeenSevenTable

/-!
# A quantitative bound on small traces through a prescribed label
-/
namespace Flagship.Containers.Routing.Precision.Spectrum.Split
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v}
variable {H : Graph V} {W : Finset V} {w : V → ℝ} {T : ℝ}
variable {f : I → Finset V} {J P Q R S L : Finset I}

open Seven
namespace SevenModel
variable {g : Fin 7 → I} {i j : Fin 7}

theorem mem (b : SevenModel f Q g) (i : Fin 7) : g i ∈ Q := by
  rw [←b.image];exact mem_image_of_mem _ (mem_univ _)

theorem pull (b : SevenModel f Q g) (hs : R ⊆ Q) :
    ∃ D, (D : Finset (Fin 7)).image g = R := by
  refine ⟨univ.filter (fun i => g i ∈ R),Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  intro x hx
  have h : x ∈ univ.image g := b.image.symm ▸ hs hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hx⟩)

theorem image_mem (b : SevenModel f Q g) (D : Finset (Fin 7)) (i : Fin 7) :
    g i ∈ D.image g ↔ i ∈ D := by
  refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
  obtain ⟨j,hj,e⟩ := mem_image.mp h
  exact b.inj e ▸ hj

theorem cost_side (b : SevenModel f Q g) (A : Finset (Fin 7)) (i : Fin 6) :
    Disjoint ((side (Seven.opposite i)).image g) (A.image g) ↔ A ⊆ side i := by
  rw [opposite_side,disjoint_iff_inter_eq_empty,←image_inter _ _ b.inj,image_eq_empty,
    ←disjoint_iff_inter_eq_empty]
  refine ⟨fun h j hj => by_contra fun hn =>
    disjoint_left.mp h (mem_sdiff.mpr ⟨mem_univ _,hn⟩) hj,
    fun h => disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv).2 (h hv')⟩

def tiny (W : Finset V) (f : I → Finset V) (Q : Finset I) (l : I) :=
  (living W f Q).filter fun v => (omissions f Q v).card ≤ 2 ∧ l ∈ omissions f Q v

theorem small_price (b : SevenModel f Q g) (a : Seven W w f T Q) (x : Fin 7) :
    6 + mass w (tiny W f Q (g x)) ≤ 2 * left W w f T Q := by
  let A (i : Fin 6) := (side (Seven.opposite i)).image g
  let t (i : Fin 6) := g (marks x i)
  have ha (i) (_ : i ∈ univ) : RowAt f Q (A i) := b.rows _
  have ht (i) (_ : i ∈ univ) : t i ∈ Q \ A i := by
    refine mem_sdiff.mpr ⟨b.mem _,?_⟩
    unfold t A
    rw [b.image_mem,opposite_side]
    exact fun h => (mem_sdiff.mp h).2 (marks_mem x i)
  have hu := a.fam.marker_sum ha ht (p:=fun _ => 1) (fun _ _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,Nat.cast_ofNat] at hu
  have hs : (antipodes x).image g ⊆ Q := fun _ h => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact b.mem _
  have hp := a.purchases hs
  rw [card_image_of_injective _ b.inj,antipode_pair,Nat.cast_ofNat] at hp
  refine (add_le_add hu (le_refl _)).trans (le_trans ?_ hp)
  rw [tiny,mass,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  have hr := (mem_filter.mp hv).2
  suffices h : (markerHits univ A t (omissions f Q v)).card +
      (if (omissions f Q v).card ≤ 2 ∧ g x ∈ omissions f Q v then 1 else 0) ≤
      ((antipodes x).image g \ omissions f Q v).card by
    have h' := mul_le_mul_of_nonneg_left (show ((markerHits univ A t (omissions f Q v)).card:ℝ) +
       ((if (omissions f Q v).card ≤ 2 ∧ g x ∈ omissions f Q v then 1 else 0 : ℕ):ℝ) ≤
       (((antipodes x).image g \ omissions f Q v).card:ℝ) by exact_mod_cast h) (a.fam.pos v)
    simpa [buy,mul_add,mul_ite] using h'
  obtain ⟨D,hD⟩ := b.pull hr.sub.1
  have he : (markerHits univ A t (D.image g)).card = score x D := by
    simp only [markerHits,A,t,b.cost_side,b.image_mem,score]
  simp only [←hD,he,b.image_mem,←image_sdiff _ _ b.inj,
    card_image_of_injective _ b.inj]
  have hf : D.card = (omissions f Q v).card := by rw [←hD,card_image_of_injective _ b.inj]
  by_cases hd : D.card ≤ 2
  · simp only [hd,true_and]
    have hn : 0 < D.card := by rw [hf]; exact card_pos.mpr hr.ne
    by_cases hh : D.card = 2
    · obtain ⟨j,k,_,rfl⟩ := card_eq_two.mp hh
      exact small_score x j k
    obtain ⟨j,rfl⟩ := card_eq_one.mp (show D.card = 1 by omega)
    simpa using small_score x j j
  obtain ⟨i,hi⟩ := b.cover _ hr (by omega)
  have eq : D = side i := by
    ext j
    rw [←b.image_mem D j,←b.image_mem (side i) j,hD,hi]
  rw [if_neg (fun h => hd h.1),add_zero,eq]
  exact large_score _ _

end SevenModel

end
end Flagship.Containers.Routing.Precision.Spectrum.Split
