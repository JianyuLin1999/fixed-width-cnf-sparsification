import WindowPoisson

/-!
# Disjoint families of cliques through distinguished points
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


def fan (Δ : ℕ) (S : Finset (Fin n)) (v : Fin n) : Host n :=
  (powersetCard Δ (univ \ S)).image (insert v)

def fans (Δ : ℕ) (S : Finset (Fin n)) := S.biUnion (fan Δ S)

def touches (Δ : ℕ) (S : Finset (Fin n)) := S.biUnion (star Δ)

theorem fan_data (hv : v ∈ S) (ht : T ∈ fan Δ S v) :
    T ∈ star Δ v ∧ (∀ w ∈ S, w ∈ T → w = v) := by
  obtain ⟨U,hU,rfl⟩ := mem_image.mp ht
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hU
  have hv' : ∀ w ∈ S, w ∉ U := fun _ h hw => (mem_sdiff.mp (hu hw)).2 h
  exact ⟨(above_iff ..).mpr ⟨by rw [card_insert_of_notMem (hv' _ hv),hc],by simp⟩,
    fun w hw h => (mem_insert.mp h).resolve_right (hv' _ hw)⟩

theorem fan_size (hv : v ∈ S) (Δ : ℕ) :
    (fan Δ S v).card = (n-S.card).choose Δ := by
  have he (T : Finset (Fin n)) (ht : T ∈ powersetCard Δ (univ \ S)) :
      (insert v T).erase v = T :=
    erase_insert (fun h => (mem_sdiff.mp ((mem_powersetCard.mp ht).1 h)).2 hv)
  have hi : Set.InjOn (insert v) ↑(powersetCard Δ (univ \ S)) :=
    fun T ht P hP h => (he T ht).symm.trans
      ((congrArg (fun B : Finset (Fin n) => B.erase v) h).trans (he P hP))
  rw [fan,card_image_of_injOn hi,card_powersetCard,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]

theorem fans_size (S : Finset (Fin n)) (Δ : ℕ) :
    (fans Δ S).card = S.card*(n-S.card).choose Δ := by
  have hd : (S:Set (Fin n)).PairwiseDisjoint (fan Δ S) := by
    intro v hv w hw hne
    refine disjoint_left.mpr ?_
    intro T ht ht'
    have hh := (fan_data hv ht).2 w hw
    exact hne (hh (((above_iff ..).mp (fan_data hw ht').1).2
      (mem_singleton_self _))).symm
  rw [fans,card_biUnion hd]
  simpa only [sum_const,smul_eq_mul] using sum_congr (s₁:=S) (s₂:=S)
    (g:=fun _ => (n-S.card).choose Δ) rfl (fun v hv => fan_size hv Δ)

theorem fans_sub (Δ : ℕ) (S : Finset (Fin n)) : fans Δ S ⊆ touches Δ S := by
  intro T ht
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp ht
  exact mem_biUnion.mpr ⟨v,hv,(fan_data hv h).1⟩

theorem touches_layer (Δ : ℕ) (S : Finset (Fin n)) : touches Δ S ⊆ layer n (Δ+1) := by
  intro T ht
  obtain ⟨v,_,h⟩ := mem_biUnion.mp ht
  exact (mem_filter.mp h).1

theorem touches_size (Δ : ℕ) (S : Finset (Fin n)) :
    (touches Δ S).card ≤ S.card * (n-1).choose Δ := by
  exact card_biUnion_le.trans (by simp [star_size])

def unhit (Δ : ℕ) (G : Host n) := holes (cliques G (Δ+1))

theorem shield_set (Δ : ℕ) (G : Host n) (S : Finset (Fin n)) :
    shield complete (touches Δ S) G = mark (S ⊆ unhit Δ G) := by
  unfold shield unhit touches
  congr 1
  apply propext
  constructor
  · intro h v hv
    refine mem_sdiff.mpr ⟨mem_univ _,fun he => ?_⟩
    obtain ⟨T,ht,hv'⟩ := mem_biUnion.mp he
    obtain ⟨hs,hp⟩ := mem_filter.mp ht
    exact h T (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hs,singleton_subset_iff.mpr hv'⟩⟩) hp
  intro h T ht he
  obtain ⟨v,hv,hv'⟩ := mem_biUnion.mp ht
  obtain ⟨hs,hp⟩ := mem_filter.mp hv'
  exact (mem_sdiff.mp (h hv)).2 (mem_biUnion.mpr
    ⟨T,mem_filter.mpr ⟨hs,he⟩,singleton_subset_iff.mp hp⟩)


end
end Flagship.Containers.Routing.Universality.Pivot
