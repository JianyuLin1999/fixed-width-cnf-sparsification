import Mathlib

/-!
# Boolean challenge and deleting one role

Every clause is a finite set of signed literals. No substitution changes
the formula. The fixed zeros can be arbitrary, including zeros from many slots.
-/

open Finset
open scoped Classical
noncomputable section

namespace Flagship.Challenge

variable {X P I A : Type*}
abbrev Clause (X : Type*) := Finset (X × Bool)
abbrev Formula (X : Type*) := Finset (Clause X)

def truth (Z : Set X) : X → Bool := fun v => if v ∈ Z then false else true

def Fails (Z : Set X) (c : Clause X) : Prop :=
  ∀ l ∈ c, truth Z l.1 ≠ l.2

def Test (G : Formula X) (Z : Set X) : Prop := ∃ c ∈ G, Fails Z c

theorem false_iff (Z : Set X) (x : X) (b : Bool) :
    truth Z x ≠ b ↔ (x ∈ Z ↔ b = true) := by
  cases b <;> by_cases h : x ∈ Z <;> simp [truth, h]

theorem test_iff (G : Formula X) (Z : Set X) :
    Test G Z ↔ ¬ (∀ c ∈ G, ∃ l ∈ c, truth Z l.1 = l.2) := by
  unfold Test Fails
  push Not
  rfl

def patch (B : Set X) (f : P ↪ X) (Y : Finset P) : Set X :=
  B ∪ f '' (↑Y : Set P)

def positives (f : P ↪ X) (e : Finset P) : Clause X :=
  e.image (fun p => (f p, true))

lemma size_pos (f : P ↪ X) (e : Finset P) : (positives f e).card = e.card :=
  card_image_of_injective _ (fun _ _ h => f.injective (congrArg Prod.fst h))

/-- If the full positive clause is missing, deleting some point preserves
the violation. The width bound is on the original, unsubstituted clause. -/
theorem delete_one [DecidableEq P] (G : Formula X) (B : Set X) (f : P ↪ X)
    (e : Finset P) (width : ∀ c ∈ G, c.card ≤ e.card)
    (bad : Test G (patch B f e)) (missing : positives f e ∉ G) :
    ∃ p ∈ e, Test G (patch B f (e.erase p)) := by
  obtain ⟨c,hc,hf⟩ := bad
  have hex : ∃ p ∈ e, (f p, true) ∉ c := by
    by_contra! hm
    have sub : positives f e ⊆ c := by
      intro l hl
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      exact hm p hp
    have eq := eq_of_subset_of_card_le sub ((width c hc).trans (size_pos f e).ge)
    exact missing (eq.symm ▸ hc)
  obtain ⟨p,hp,hn⟩ := hex
  refine ⟨p,hp,c,hc,?_⟩
  rintro ⟨v,b⟩ hv
  apply (false_iff _ v b).mpr
  have h := (false_iff _ v b).mp (hf (v,b) hv)
  constructor
  · rintro (hx | ⟨q,hq,rfl⟩)
    · exact h.mp (Or.inl hx)
    · exact h.mp (Or.inr ⟨q, (mem_erase.mp hq).2, rfl⟩)
  · intro hb
    rcases h.mpr hb with hx | ⟨q,hq,rfl⟩
    · exact Or.inl hx
    · have hne : q ≠ p := by
        rintro rfl
        subst b
        exact hn hv
      exact Or.inr ⟨q, mem_erase.mpr ⟨hne,hq⟩, rfl⟩

def ind (T : Prop) : ℝ := if T then 1 else 0

lemma nonneg (T : Prop) : 0 ≤ ind T := by unfold ind; split <;> norm_num

variable {U : Type*} [Fintype U] [Nonempty U] [DecidableEq P]

def deletedDensity (draw : U → Finset P) (k : ℕ) (T : Finset P → Prop) : ℝ :=
  (∑ u, ∑ p ∈ draw u, ind (T ((draw u).erase p))) / ((Fintype.card U:ℝ) * k)

/-- Counting with multiplicities of the original independent draws gives
the uniform deleted-role test. No injectivity of draw is required. -/
theorem density_lower (G : Formula X) (B : Set X) (f : P ↪ X)
    (draw : U → Finset P) {k : ℕ} (hk : 0 < k) (sz : ∀ u, (draw u).card = k)
    (width : ∀ c ∈ G, c.card ≤ k)
    (bad : Fintype.card U / (2:ℝ) ≤ ∑ u, ind (Test G (patch B f (draw u))))
    (free : ∑ u, ind (positives f (draw u) ∈ G) ≤ Fintype.card U / (4:ℝ)) :
    1/(4*(k:ℝ)) ≤ deletedDensity draw k (fun Y => Test G (patch B f Y)) := by
  have hb (u : U) : ind (Test G (patch B f (draw u))) -
        ind (positives f (draw u) ∈ G) ≤
        ∑ p ∈ draw u, ind (Test G (patch B f ((draw u).erase p))) := by
    have hn := sum_nonneg (s := draw u) (fun p _ =>
      nonneg (Test G (patch B f ((draw u).erase p))))
    by_cases h : Test G (patch B f (draw u))
    · by_cases e : positives f (draw u) ∈ G
      · simp [h,e,show ind True = 1 by simp [ind]]
        exact hn
      obtain ⟨p,hp,he⟩ := delete_one G B f (draw u) (by rw [sz]; exact width) h e
      have hh := single_le_sum (f := fun q => ind (Test G (patch B f ((draw u).erase q))))
        (fun _ _ => nonneg _) hp
      simpa [ind,h,e,he] using hh
    · exact (sub_nonpos.mpr ((by simp [ind,h] : ind _ ≤ 0).trans (nonneg _))).trans hn
  have ht := sum_le_sum (s := univ) (fun u _ => hb u)
  rw [sum_sub_distrib] at ht
  unfold deletedDensity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hl := mul_le_mul_of_nonneg_right
    (show (Fintype.card U:ℝ)/4 ≤ ∑ u, ∑ p ∈ draw u,
      ind (Test G (patch B f ((draw u).erase p))) by linarith)
    (show 0 ≤ 4*(k:ℝ) by positivity)
  linarith

section Slots
variable [Fintype I] [Fintype P] [DecidableEq I]
    (E : I × P ↪ X) (Z : A → Set P)

def slot (i : I) : P ↪ X :=
  ⟨fun p => E (i,p), fun _ _ h => congrArg Prod.snd (E.injective h)⟩

def zeros (w : I → A) : Set X :=
  {v | ∃ j p, p ∈ Z (w j) ∧ E (j,p) = v}

def fixed (S : Finset I) (x : I → A) : Set X :=
  {v | ∃ j ∈ S, ∃ p ∈ Z (x j), E (j,p) = v}

def point (p : P) (a : A) : ℝ := ind (p ∈ Z a)

def localHit (M : Finset P) (a : A) : ℝ := ind (∃ p ∈ M, p ∈ Z a)

omit [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] in
lemma patch_sub {S : Finset I} {x w : I → A} {Y : Finset P} {i : I}
    (agree : ∀ j ∈ S, w j = x j) (onGraph : ↑Y ⊆ Z (w i)) :
    patch (fixed E Z S x) (slot E i) Y ⊆ zeros E Z w := by
  rintro _ (⟨j,hj,p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  · exact ⟨j,p,by rwa [agree j hj],rfl⟩
  · exact ⟨i,p,onGraph hp,rfl⟩

omit [DecidableEq P] in
/-- The two lists are selected from the observed test alone. In particular
they cannot depend on the unobserved part of the accepted word. -/
theorem lists (G : Formula X) (k : ℕ) (width : ∀ c ∈ G, c.card ≤ k)
    (S : Finset I) (x : I → A) (i : I) (Y : Finset P) :
    ∃ (M : Finset P) (L : Finset (I × P)),
    M.card ≤ k ∧ Disjoint M Y ∧ L.card ≤ k ∧ (∀ z ∈ L, z.1 ∉ S ∧ z.1 ≠ i) ∧
    ∀ w : I → A, (∀ j ∈ S, w j = x j) → ¬ Test G (zeros E Z w) → ↑Y ⊆ Z (w i) →
      ind (Test G (patch (fixed E Z S x) (slot E i) Y)) ≤
        localHit Z M (w i) + ∑ z ∈ L, point Z z.2 (w z.1) := by
  let B := patch (fixed E Z S x) (slot E i) Y
  by_cases h : Test G B
  case neg =>
    refine ⟨∅,∅,by simp, by simp, by simp, by simp,?_⟩
    intro w _ _ _
    change ind (Test G B) ≤ _
    simp [localHit, ind, h]
  obtain ⟨c,hc,hf⟩ := h
  let M := univ.filter fun p => (E (i,p), false) ∈ c
  let L := univ.filter fun z : I × P => (E z, false) ∈ c ∧ z.1 ∉ S ∧ z.1 ≠ i
  refine ⟨M,L,?_,?_,?_,fun _ hz => (mem_filter.mp hz).2.2,?_⟩
  · apply le_trans _ (width c hc)
    apply card_le_card_of_injOn (fun p => (E (i,p),false))
    · exact fun p hp => (mem_filter.mp hp).2
    · exact fun _ _ _ _ he => congrArg Prod.snd (E.injective (congrArg Prod.fst he))
  · refine disjoint_left.mpr fun p hp hy => ?_
    have hh := (false_iff B (E (i,p)) false).mp (hf _ (mem_filter.mp hp).2)
    exact Bool.false_ne_true (hh.mp (Or.inr ⟨p,hy,rfl⟩))
  · apply le_trans _ (width c hc)
    apply card_le_card_of_injOn (fun z => (E z,false))
    · exact fun z hz => (mem_filter.mp hz).2.1
    · exact fun _ _ _ _ he => E.injective (congrArg Prod.fst he)
  intro w agree accept onGraph
  have hs := patch_sub E Z agree onGraph
  obtain ⟨⟨v,b⟩,hv,he⟩ := (not_not.mp (mt (test_iff G (zeros E Z w)).mpr accept)) c hc
  have h₁ := (false_iff B v b).mp (hf _ hv)
  have h₂ : ¬(v ∈ zeros E Z w ↔ b = true) :=
    mt (false_iff _ v b).mpr (not_not.mpr he)
  have hb : b = false := by
    cases b
    · rfl
    · exact (h₂ ⟨fun _ => rfl,fun _ => hs (h₁.mpr rfl)⟩).elim
  subst b
  have hvb : v ∉ B := fun hv' => Bool.false_ne_true (h₁.mp hv')
  have hz : v ∈ zeros E Z w := by
    by_contra hn
    exact h₂ (by simp [hn])
  obtain ⟨j,p,hp,rfl⟩ := hz
  have hj : j ∉ S := fun hj => hvb (Or.inl ⟨j,hj,p,by rwa [← agree j hj],rfl⟩)
  have htest : Test G B := ⟨c,hc,hf⟩
  change ind (Test G B) ≤ _
  rw [show ind (Test G B) = 1 by simp [ind,htest]]
  by_cases hji : j = i
  · subst j
    have hex : ∃ p ∈ M, p ∈ Z (w i) := ⟨p,mem_filter.mpr ⟨mem_univ _,hv⟩,hp⟩
    rw [show localHit Z M (w i) = 1 by simp [localHit, ind, hex]]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => nonneg _)
  · have hmem : (j,p) ∈ L := mem_filter.mpr ⟨mem_univ _,hv,hj,hji⟩
    have hl := single_le_sum (f := fun z : I × P => point Z z.2 (w z.1))
      (fun _ _ => nonneg _) hmem
    exact (show 1 ≤ ∑ z ∈ L, point Z z.2 (w z.1) by
      simpa only [show point Z (j,p).2 (w (j,p).1) = 1 by simp [point,ind,hp]] using hl).trans
        (le_add_of_nonneg_left (nonneg _))
end Slots
end Flagship.Challenge
