import ReuseRectangle

/-!
# The strict occurrence bound for a graph with no four-cycle
-/
namespace Flagship.Containers.Routing.Reused.Hierarchy
open Finset Function Fragments
open scoped Classical
noncomputable section
variable {V R : Type*} [DecidableEq V] [DecidableEq R]
variable {P Q : Finset V → Prop} {W U X Y Z S E F T I J D : Finset V} {H A G B : Graph V}
variable {q p x y z t a b c d e h w δ : ℝ} {m k n i l r j : ℕ}
variable {C : Finset V} {N : Graph R} {π : V → R} {v u : V} {d : ℕ}

theorem sides (hd : Disjoint U T) (hp : Off U P) (hq : Off T Q)
    (hS : P S) (hS' : Q S) (h₁ : ¬ P (insert u (insert v S)))
    (h₂ : ¬Q (insert u (insert v S))) :
    (u ∈ U ∧ v ∈ T ∧ ¬P (insert u S) ∧ ¬Q (insert v S)) ∨
    (v ∈ U ∧ u ∈ T ∧ ¬P (insert v S) ∧ ¬Q (insert u S)) := by
  by_cases hu : u ∈ U
  · rw [hq u (disjoint_left.mp hd hu)] at h₂
    have hv : v ∈ T := by
      by_contra hv
      rw [hq v hv] at h₂
      exact h₂ hS'
    rw [insert_comm,hp v (disjoint_right.mp hd hv)] at h₁
    exact .inl ⟨hu,hv,h₁,h₂⟩
  rw [hp u hu] at h₁
  have hv : v ∈ U := by
    by_contra hv
    rw [hp v hv] at h₁
    exact h₁ hS
  rw [insert_comm,hq v (disjoint_left.mp hd hv)] at h₂
  have ht : u ∈ T := by
    by_contra ht
    rw [hq u ht] at h₂
    exact h₂ hS'
  exact .inr ⟨hv,ht,h₁,h₂⟩

theorem rectangle (hd : Disjoint U T) (hp : ReadTree P U i) (hq : ReadTree Q T j)
    (hS : P S) (hS' : Q S) (hn : Thin N)
    (he : Marks π C S (fun X => P X ∨ Q X) N) :
    Bound π C S (U ∪ T) (fun X => P X ∨ Q X) := by
  let A := (U ∩ C).filter (fun u => ¬P (insert u S))
  let B := (T ∩ C).filter (fun v => ¬Q (insert v S))
  have hm : ∀ x ∈ A.image π, ∀ y ∈ B.image π, ({x,y} : Finset R) ∈ N := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨hu,h₁⟩ := mem_filter.mp hu
    obtain ⟨hv,h₂⟩ := mem_filter.mp hv
    refine he u (mem_inter.mp hu).2 v (mem_inter.mp hv).2 ?_
    intro hh
    rcases hh with h|h
    · rw [insert_comm] at h
      exact h₁ (hp.down h (subset_insert _ _))
    exact h₂ (hq.down h (subset_insert _ _))
  refine ⟨matrix (A.image π) (B.image π),?_,?_⟩
  · intro u hu v hv hh
    rcases sides hd hp.outside hq.outside hS hS'
      (fun h => hh (.inl h)) (fun h => hh (.inr h)) with ⟨h,k,x,y⟩|⟨h,k,x,y⟩
    · exact matrix_of (mem_image_of_mem _ (mem_filter.mpr ⟨mem_inter.mpr ⟨h,hu⟩,x⟩))
        (mem_image_of_mem _ (mem_filter.mpr ⟨mem_inter.mpr ⟨k,hv⟩,y⟩))
    · rw [pair_comm]
      exact matrix_of (mem_image_of_mem _ (mem_filter.mpr ⟨mem_inter.mpr ⟨h,hv⟩,x⟩))
        (mem_image_of_mem _ (mem_filter.mpr ⟨mem_inter.mpr ⟨k,hu⟩,y⟩))
  · intro ht
    rw [size_add hd]
    exact (hn.width _ _ hm ht).trans_le (Nat.add_le_add
      (card_image_le.trans (card_le_card (filter_subset _ _)))
      (card_image_le.trans (card_le_card (filter_subset _ _))))

theorem pairs (h : ReadTree P U k) (hS : P S) (hn : Thin N)
    (he : Marks π C S P N) : Bound π C S U P := by
  induction h with
  | leaf w =>
    refine ⟨∅,?_,fun h => by simp at h⟩
    have ha : ∀ u ∈ C, w ≠ u := by
      intro u hu hw
      have hi := he u hu u hu (fun h => h (by simp [hw]))
      exact hn.1 (π u) (by simpa using hi)
    intro u hu v hv hh
    exact (hh (show w ∉ insert u (insert v S) by
      simp [ha u hu,ha v hv,show w ∉ S from hS])).elim
  | both hp hq hd ih jh =>
    exact (ih hS.1 (fun u hu v hv hh => he u hu v hv (fun h => hh h.1))).sum
      (jh hS.2 (fun u hu v hv hh => he u hu v hv (fun h => hh h.2))) hd
  | @any P Q U T i j hp hq hd ih jh =>
    by_cases ha : P S
    · by_cases hb : Q S
      · exact rectangle hd hp hq ha hb hn he
      refine (ih ha ?_).up subset_union_left (fun _ _ _ _ h hp => h (.inl hp))
      exact fun u hu v hv hh => he u hu v hv (fun h => h.elim hh
        (fun hq' => hb (hq.down hq' ((subset_insert _ _).trans (subset_insert _ _)))))
    refine (jh (hS.resolve_left ha) ?_).up subset_union_right (fun _ _ _ _ h hq => h (.inr hq))
    exact fun u hu v hv hh => he u hu v hv (fun h => h.elim
      (fun hp' => ha (hp.down hp' ((subset_insert _ _).trans (subset_insert _ _)))) hh)

end
end Flagship.Containers.Routing.Reused.Hierarchy
