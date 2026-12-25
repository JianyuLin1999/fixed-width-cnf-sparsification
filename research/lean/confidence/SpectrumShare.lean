import SpectrumFree

/-!
# Inequalities on the graph of pairwise overlaps
-/
namespace Flagship.Containers.Routing.Precision.Spectrum
open Finset Function Fragments Profile Pivotal Real
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} [DecidableEq I]
variable {H G A K : Graph V} {W U X Y S F E D B Z : Finset V} {v₀ : V}
variable {w : V → ℝ} {a b c t s p q x y z δ L T ε R η M : ℝ}
variable {i j k d m n h r : ℕ}

variable {f : Fin n → Finset V} {i j k l a b : Fin n}

theorem share_symm (w : V → ℝ) (f : Fin n → Finset V) (i j : Fin n) :
    share w f i j = share w f j i := by
  by_cases h : i = j
  · rw [h]
  simp only [share,piece,if_neg h,if_neg (Ne.symm h),inter_comm]

theorem share_zero (w : V → ℝ) (f : Fin n → Finset V) (i : Fin n) :
    share w f i i = 0 := by simp [share,piece,mass]

theorem States.row (h : States H W w T f) (i : Fin n) :
    ∑ j, share w f i j ≤ mass w (active f) - T := by
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (piece f i) :=
    fun _ _ _ _ hjk => h.separate i hjk
  rw [←h.free_size i]
  unfold share mass
  rw [←sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun j _ => piece_in _ _ j)
    (fun v _ _ => (h.pos v).le)

theorem States.edge (h : States H W w T f) (hij : i ≠ j) :
    share w f i j + 1 ≤ mass w (active f) - T := by
  have h₁ := (h.opt j).distance (h.opt i) h.budget h.pos (h.inj.ne hij.symm)
  have he : free f i \ free f j = f j \ f i := by
    ext v
    have ha := @active_in V _ n f j v
    simp only [free,mem_sdiff]
    tauto
  rw [←h.free_size i,share,piece,if_neg hij,mass,mass]
  have h₂ := split_sum (free f i) (free f j) w
  rw [he] at h₂
  linarith

theorem States.cross (h : States H W w T f) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hp : 0 < share w f j k) :
    share w f i j + share w f i k + 1 ≤ mass w (active f) - T := by
  have hm : (free f j ∩ free f k).Nonempty := by
    by_contra hx
    simp [share,piece,hjk,mass,not_nonempty_iff_eq_empty.mp hx] at hp
  obtain ⟨v,hv⟩ := hm
  obtain ⟨hj,hk⟩ := mem_inter.mp hv
  have hi : v ∈ f i := by
    by_contra hn
    exact h.no_triple hij hik hjk (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,hn⟩) hj hk
  let A := piece f i j ∪ piece f i k
  have ha : A ⊆ free f i := union_subset (piece_in _ _ _) (piece_in _ _ _)
  have hu : 1 ≤ ∑ v ∈ free f i \ A, w v := by
    refine graph_link h.pos h.rank h.budget (h.opt i) hi (h.opt j) (mem_sdiff.mp hj).2 ?_
    intro u _ hn hh
    have h₁ := hh _ (h.opt j) (mem_sdiff.mp hj).2
    have h₂ := hh _ (h.opt k) (mem_sdiff.mp hk).2
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨active_in f j h₁,hn⟩,?_⟩
    simp [A,piece,hij,hik,free,h₁,h₂]
  have hx := sum_sdiff (f:=w) ha
  unfold A at hx
  rw [sum_union (h.separate i hjk)] at hx
  rw [←h.free_size i]
  unfold share mass
  unfold A at hu
  linarith

end
end Flagship.Containers.Routing.Precision.Spectrum
