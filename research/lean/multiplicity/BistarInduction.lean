import BistarLeaf

/-!
# All sparse binary CNFs split into products with one factor per saved clause
-/
namespace Flagship.Binary.Stars
open Finset Function Rate Multiplicity Parity
open scoped Classical
noncomputable section
variable {n s m k L b t : ℕ} {W X U D E : Finset (Fin n)} {i j : Fin n}
variable {G H : CNF n} {c : Clause n} {a d : Bool} {A B C : Assignment n}
variable {S T R : Finset (Assignment n)} {J : Finset (Finset (Fin n))}
variable {p : Bool}
local notation "Slice" => Parity.Region
local notation "Core" => Parity.Minimal

def Reduces (W : Finset (Fin n)) := ∀ (S : Finset (Assignment n)) G s,
  Slice S G W → width 2 G → G.card + s ≤ W.card → Normal W s S

theorem pinned (ih : Reduces (W.erase j)) (h : Slice S G W) (hw : width 2 G)
    (hs : G.card + s ≤ W.card) (hj : j ∈ W) (hc : c ∈ G) (ha : (j,a) ∈ c) :
    Normal W s (sectionAt S j a) := by
  refine (ih _ _ _ (h.pin ha) (fun x hx => hw x (mem_of_mem_erase hx)) ?_).wider
    (erase_subset _ _)
  have he := card_erase_add_one hc
  have hf := card_erase_add_one hj
  omega

theorem isolated (ih : Reduces (W.erase i)) (h : Slice S G W) (hw : width 2 G)
    (hs : G.card + (s+1) ≤ W.card) (hi : i ∈ W) (ho : ∀ c ∈ G, ¬uses i c) :
    Normal W (s+1) S := by
  have hh : Slice (sectionAt S i true) G (W.erase i) := by
    constructor
    · exact fun _ ha => h.legal _ (mem_section.mp ha).1
    intro A ha B hb he
    obtain ⟨ha,hi⟩ := mem_section.mp ha
    exact mem_section.mpr ⟨h.closed _ ha _ hb (fun _ hk =>
      he _ (fun hh => hk (mem_of_mem_erase hh))),(he _ (notMem_erase _ _)).trans hi⟩
  have hm := ih _ _ s hh hw (by have := card_erase_add_one hi; omega)
  have hu (A : Assignment n) (ha : A ∈ S) (a : Bool) : update A i a ∈ S :=
    h.closed _ ha _ (fun c hc => preserves (h.legal _ ha) hc (ho _ hc) _)
      (fun j hj => update_of_ne (ne_of_mem_of_not_mem hi hj).symm _ _)
  have he : S = liftStar (sectionAt S i true) {i} := by
    ext A
    rw [liftStar,mem_biUnion]
    constructor
    · intro ha
      refine ⟨_,mem_section.mpr ⟨hu _ ha true,update_self ..⟩,in_star.mpr ?_⟩
      by_cases he : A i = true
      · exact Or.inl (by rw [← he,update_eq_self])
      exact Or.inr ⟨_,mem_singleton_self _,backward he⟩
    rintro ⟨B,hb,h₁⟩
    rcases in_star.mp h₁ with rfl|⟨j,hj,rfl⟩
    · exact (mem_section.mp hb).1
    obtain rfl := mem_singleton.mp hj
    exact hu _ (mem_section.mp hb).1 _
  rw [he]
  apply hm.lift (erase_subset ..) (by simp) (singleton_subset_iff.mpr hi) (by simp [Tiny])
  intro A ha B hb j hj
  obtain rfl := mem_singleton.mp hj
  exact (mem_section.mp ha).2.trans (mem_section.mp hb).2.symm

theorem split_leaf (ih : Reduces (W \ X)) (h : Slice S G W) (hw : width 2 G)
    (hs : G.card + (s+1) ≤ W.card) (hx : Core G X) (hsub : X ⊆ W)
    (hi : i ∈ X) (hj : j ∈ X) (hl : Leaf G i j a d) (hp : Pure G j d) :
    Normal W (s+1) S := by
  have hs' : (G \ incident G X).card + s ≤ (W \ X).card := by
    have he := card_sdiff_add_card_eq_card hsub
    have hf := card_sdiff_add_card_eq_card (show incident G X ⊆ G from filter_subset _ _)
    have hg := hx.size
    omega
  have hn (p : Bool) : Normal W (s+1) (wing S i j a d p) := by
    have hh := ih _ _ s (base_region (a:=a) (d:=d) (p:=p) (cut_region h hx hw) hi hj)
      (fun _ hc => hw _ (mem_sdiff.mp hc).1) hs'
    have hD := (petal_sub i j p).trans
      (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩)
    refine hh.lift sdiff_subset ?_ (hD.trans hsub) (petal_tiny ..) ?_
    · exact disjoint_left.mpr fun _ hr hh => (mem_sdiff.mp hh).2 (hD hr)
    intro A ha B hb r hr
    exact base_fixed _ _ _ _ _ _ _ ha _ hb _ (petal_sub i j p hr)
  rw [wings hl h (hsub hi) (hsub hj) hp]
  exact .union (wing_disjoint ..) (hn false) (hn true)

theorem reduce (W : Finset (Fin n)) : Reduces W := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro S G s h hw hs
    cases s with
    | zero => exact zero _ _
    | succ s =>
      obtain ⟨X,hsub,hx⟩ := minimal (G:=G) (W:=W) (by omega)
      obtain ⟨i,hi,ho | ⟨j,hj,a,d,hl⟩⟩ := hx.either hw
      · exact isolated (ih _ (erase_ssubset (hsub hi))) h hw hs (hsub hi) ho
      by_cases hp : Pure G j d
      · have hlt : W \ X ⊂ W :=
          ⟨sdiff_subset,fun he => (mem_sdiff.mp (he (hsub hi))).2 hi⟩
        exact split_leaf (ih _ hlt) h hw hs hx hsub hi hj hl hp
      unfold Parity.Pure at hp
      push Not at hp
      obtain ⟨e,he,hd⟩ := hp
      have hh := ih _ (erase_ssubset (hsub hj))
      exact by_bit j d (pinned hh h hw hs (hsub hj) hl.2.1 (by simp))
        (pinned hh h hw hs (hsub hj) he hd)

theorem normal_form (hw : width 2 G) (hs : G.card + s ≤ n) :
    Normal univ s (models G) :=
  reduce univ _ G s ⟨fun _ => model.mp, fun _ _ _ hb _ => model.mpr hb⟩ hw
    (by simpa using hs)

end
end Flagship.Binary.Stars
