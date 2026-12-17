import Mathlib

/-!
# Finite statements on projected CNFs

The sections use direct Boolean semantics for arbitrary signed clauses, including
empty and tautological ones. Coordinates in the left summand are observed.
-/

namespace Flagship.Projected

open Finset

noncomputable section

open scoped Classical

abbrev Lit (V : Type*) := V × Bool
abbrev Clause (V : Type*) := Finset (Lit V)
abbrev CNF (V : Type*) := Finset (Clause V)
abbrev Assignment (V : Type*) := V → Bool

variable {V U X A : Type*}

def Sat (F : CNF V) (x : Assignment V) : Prop :=
  ∀ C ∈ F, ∃ l ∈ C, x l.1 = l.2

def Width (F : CNF V) (k : ℕ) : Prop := ∀ C ∈ F, C.card ≤ k

def Proj (F : CNF (X ⊕ A)) : Set (Assignment X) :=
  {x | ∃ y : Assignment A, Sat F (Sum.elim x y)}

def Unique (F : CNF (X ⊕ A)) : Prop :=
  ∀ (x : Assignment X) (y z : Assignment A),
    Sat F (Sum.elim x y) → Sat F (Sum.elim x z) → y = z

/-! ## Literal and constant substitution -/

abbrev Atom (V : Type*) := Bool ⊕ Lit V

def value (x : Assignment V) : Atom V → Bool
  | .inl b => b
  | .inr l => (x l.1 == l.2)

def repl (σ : V → Atom U) (l : Lit V) : Clause U :=
  match σ l.1 with
  | .inl _ => ∅
  | .inr m => {(m.1, (m.2 == l.2))}

theorem repl_spec (σ : V → Atom U) (l : Lit V) (x : Assignment U) :
    value x (σ l.1) = l.2 ↔ σ l.1 = .inl l.2 ∨ ∃ m ∈ repl σ l, x m.1 = m.2 := by
  unfold repl
  cases h : σ l.1 with
  | inl b => simp [value]
  | inr m =>
    simp [value]
    cases hx : x m.1 <;> cases hm : m.2 <;> cases hl : l.2 <;> decide

def substCNF (F : CNF V) (σ : V → Atom U) : CNF U :=
  (F.filter fun C => ¬∃ l ∈ C, σ l.1 = .inl l.2).image fun C => C.biUnion (repl σ)

theorem subst_sat (F : CNF V) (σ : V → Atom U) (x : Assignment U) :
    Sat (substCNF F σ) x ↔ Sat F (fun v => value x (σ v)) := by
  constructor
  · intro h C hc
    by_cases hfix : ∃ l ∈ C, σ l.1 = .inl l.2
    · obtain ⟨l, hl, he⟩ := hfix
      exact ⟨l, hl, (repl_spec σ l x).2 (Or.inl he)⟩
    · obtain ⟨m, hm, he⟩ := h _ (mem_image_of_mem (f := fun D : Clause V => D.biUnion (repl σ))
        (mem_filter.mpr ⟨hc, hfix⟩))
      obtain ⟨l, hl, hm⟩ := mem_biUnion.mp hm
      exact ⟨l, hl, (repl_spec σ l x).2 (Or.inr ⟨m, hm, he⟩)⟩
  · intro h D hd
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hd
    obtain ⟨hc, hn⟩ := mem_filter.mp hc
    obtain ⟨l, hl, he⟩ := h C hc
    obtain hfix | ⟨m, hm, he⟩ := (repl_spec σ l x).mp he
    · exact (hn ⟨l, hl, hfix⟩).elim
    · exact ⟨m, mem_biUnion.mpr ⟨l, hl, hm⟩, he⟩

theorem subst_card (F : CNF V) (σ : V → Atom U) :
    (substCNF F σ).card ≤ F.card :=
  card_image_le.trans (card_filter_le _ _)

theorem Width.subst {F : CNF V} {k : ℕ} (h : Width F k) (σ : V → Atom U) :
    Width (substCNF F σ) k := by
  intro D hd
  obtain ⟨C, hc, rfl⟩ := mem_image.mp hd
  have hb : ∀ l ∈ C, (repl σ l).card ≤ 1 := by
    intro l _
    unfold repl
    split <;> simp
  exact (card_biUnion_le_card_mul C _ 1 hb).trans
    (by simpa using h C (mem_filter.mp hc).1)

/-! ## Only the witnesses that occur need names -/

def active (F : CNF (X ⊕ A)) : Finset A :=
  (F.biUnion (fun C => C.image Prod.fst)).toRight

theorem active_le {F : CNF (X ⊕ A)} {k : ℕ} (h : Width F k) :
    (active F).card ≤ k * F.card := by
  unfold active
  rw [Nat.mul_comm]
  exact card_toRight_le.trans
    (card_biUnion_le_card_mul _ _ _ (fun C hc => card_image_le.trans (h C hc)))

def rename (F : CNF (X ⊕ A)) {b : ℕ} (e : ↥(active F) ↪ Fin b) :
    X ⊕ A → Atom (X ⊕ Fin b)
  | .inl i => .inr (.inl i, true)
  | .inr a => if h : a ∈ active F then .inr (.inr (e ⟨a,h⟩), true) else .inl false

theorem rename_proj (F : CNF (X ⊕ A)) {b : ℕ} (e : ↥(active F) ↪ Fin b) :
    Proj (substCNF F (rename F e)) = Proj F := by
  ext x
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun a => value (Sum.elim x z) (rename F e (.inr a)), ?_⟩
    have he : Sum.elim x (fun a => value (Sum.elim x z) (rename F e (.inr a))) =
        fun v => value (Sum.elim x z) (rename F e v) := by
      funext v
      cases v with
      | inl i => simp [rename, value]
      | inr _ => rfl
    rw [he]
    exact (subst_sat _ _ _).mp hz
  · rintro ⟨y, hy⟩
    let z := Function.extend e (fun a => y a.val) (fun _ => false)
    refine ⟨z, (subst_sat _ _ _).mpr ?_⟩
    intro C hc
    obtain ⟨⟨i, s⟩, hi, h⟩ := hy C hc
    refine ⟨(i, s), hi, ?_⟩
    cases i with
    | inl i =>
      change x i = s at h
      simp [rename, value, h]
    | inr a =>
      have ha : a ∈ active F := mem_toRight.mpr (mem_biUnion.mpr
        ⟨C, hc, mem_image.mpr ⟨(.inr a, s), hi, rfl⟩⟩)
      have hz : z (e ⟨a,ha⟩) = y a := e.injective.extend_apply _ _ _
      simpa [rename, ha, value, hz] using h

theorem compress (F : CNF (X ⊕ A)) {k p b : ℕ} (hw : Width F k) (hp : F.card ≤ p)
    (hb : (active F).card ≤ b) :
    ∃ G : CNF (X ⊕ Fin b), Width G k ∧ G.card ≤ p ∧ Proj G = Proj F := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥(active F) ≤ Fintype.card (Fin b) by simpa using hb)
  exact ⟨_, hw.subst (rename F e), (subst_card F _).trans hp, rename_proj F e⟩

/-! ## A single predetermined dictionary and its finite cardinal bound -/

def B (n k : ℕ) : ℕ := ∑ i ∈ range (k+1), n.choose i

def small (s : Finset V) (k : ℕ) : Finset (Finset V) :=
  (range (k+1)).biUnion fun i => s.powersetCard i

theorem mem_small {s t : Finset V} {k : ℕ} :
    t ∈ small s k ↔ t ⊆ s ∧ t.card ≤ k := by
  simp [small, mem_powersetCard, and_comm, and_left_comm]

theorem card_small (s : Finset V) (k : ℕ) : (small s k).card = B s.card k := by
  unfold small
  rw [card_biUnion]
  · simp [B, card_powersetCard]
  · intro i _ j _ hij
    apply disjoint_left.mpr
    intro t hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

def dictionary (X : Type*) [Fintype X] (b k p : ℕ) : Finset (Set (Assignment X)) :=
  (small (small (univ : Finset (Lit (X ⊕ Fin b))) k) p).image Proj

theorem dictionary_card (X : Type*) [Fintype X] (b k p : ℕ) :
    (dictionary X b k p).card ≤ B (B ((Fintype.card X + b) * 2) k) p := by
  unfold dictionary
  refine card_image_le.trans ?_
  simp [card_small, Lit, Fintype.card_prod, Fintype.card_sum]

theorem in_dictionary [Fintype X] (F : CNF (X ⊕ A)) {k p b : ℕ}
    (hw : Width F k) (hp : F.card ≤ p) (hb : (active F).card ≤ b) :
    Proj F ∈ dictionary X b k p := by
  obtain ⟨G, hg, hgp, he⟩ := compress F hw hp hb
  exact mem_image.mpr ⟨G, mem_small.mpr
    ⟨fun C hc => mem_small.mpr ⟨subset_univ C, hg C hc⟩, hgp⟩, he⟩

theorem in_dictionary_finite [Fintype X] [Fintype A] (F : CNF (X ⊕ A)) {k p : ℕ}
    (hw : Width F k) (hp : F.card ≤ p) :
    Proj F ∈ dictionary X (min (Fintype.card A) (k*p)) k p :=
  in_dictionary F hw hp (le_min (card_le_univ _)
    ((active_le hw).trans (Nat.mul_le_mul_left k hp)))

theorem in_dictionary_unlimited [Fintype X] (F : CNF (X ⊕ A)) {k p : ℕ}
    (hw : Width F k) (hp : F.card ≤ p) :
    Proj F ∈ dictionary X (k*p) k p :=
  in_dictionary F hw hp ((active_le hw).trans (Nat.mul_le_mul_left k hp))

/-! ## Unique existential bits at width two -/

def mb (a b c : Bool) : Bool := if a = b then a else c

def majority (x y z : Assignment V) : Assignment V := fun i => mb (x i) (y i) (z i)

theorem maj_sat {F : CNF V} (hw : Width F 2) {x y z : Assignment V}
    (hx : Sat F x) (hy : Sat F y) (hz : Sat F z) : Sat F (majority x y z) := by
  intro C hc
  obtain ⟨a, ha, hxa⟩ := hx C hc
  obtain ⟨b, hb, hyb⟩ := hy C hc
  obtain ⟨c, hd, hzc⟩ := hz C hc
  by_cases hab : a = b
  · subst b
    exact ⟨a, ha, by simp [majority, mb, hxa, hyb]⟩
  by_cases hac : a = c
  · subst c
    refine ⟨a, ha, ?_⟩
    simp [majority, mb, hxa, hzc]
  by_cases hbc : b = c
  · subst c
    refine ⟨b, hb, ?_⟩
    simp [majority, mb, hyb, hzc]
  exact (not_lt_of_ge (hw C hc) (two_lt_card.mpr
    ⟨a, ha, b, hb, c, hd, hab, hac, hbc⟩)).elim

def sep [Fintype X] (x y : Assignment X) : Finset X :=
  univ.filter fun i => x i ≠ y i

theorem sep_iff [Fintype X] {x y : Assignment X} {i : X} :
    i ∈ sep x y ↔ x i ≠ y i := by simp [sep]

/-- A single-valued, majority-closed bit on a partial Boolean domain is
constant or one signed coordinate. The projected domain may be empty. -/
theorem maj_bit [Fintype X] (R : Assignment X → Bool → Prop)
    (hu : ∀ x a b, R x a → R x b → a = b)
    (hm : ∀ x y z b, R x false → R y true → R z b → R (majority x y z) b) :
    ∃ l : Atom X, ∀ x b, R x b → value x l = b := by
  by_cases h0 : ∃ x, R x false
  case neg =>
    refine ⟨.inl true, fun x b h => ?_⟩
    cases b
    · exact (h0 ⟨x,h⟩).elim
    · rfl
  by_cases h1 : ∃ y, R y true
  case neg =>
    refine ⟨.inl false, fun x b h => ?_⟩
    cases b
    · rfl
    · exact (h1 ⟨x,h⟩).elim
  have hex : ∃ d, ∃ x y, R x false ∧ R y true ∧ (sep x y).card = d := by
    obtain ⟨x,hx⟩ := h0
    obtain ⟨y,hy⟩ := h1
    exact ⟨_, x, y, hx, hy, rfl⟩
  obtain ⟨x, y, hx, hy, hd⟩ := Nat.find_spec hex
  have hxy : x ≠ y := by
    intro he
    subst y
    exact Bool.false_ne_true (hu x _ _ hx hy)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp hxy
  refine ⟨.inr (i, y i), fun z b hz => ?_⟩
  have h := hm _ _ _ _ hx hy hz
  have hzi : majority x y z i = z i := by simp [majority, mb, hi]
  have hcoord : ∀ j, x j = y j → majority x y z j = y j :=
    fun j he => by simp [majority, mb, he]
  cases b
  · have hsub : sep (majority x y z) y ⊆ sep x y := by
      intro j hj
      exact sep_iff.mpr fun he => (sep_iff.mp hj) (hcoord j he)
    have hmin : (sep x y).card ≤ (sep (majority x y z) y).card :=
      hd.trans_le (Nat.find_min' hex ⟨_, _, h, hy, rfl⟩)
    have he := eq_of_subset_of_card_le hsub hmin
    have hn : majority x y z i ≠ y i := sep_iff.mp (he ▸ sep_iff.mpr hi : i ∈ sep (majority x y z) y)
    rw [hzi] at hn
    simp [value, hn]
  · have hsub : sep x (majority x y z) ⊆ sep x y := by
      intro j hj
      exact sep_iff.mpr fun he => (sep_iff.mp hj) (he.trans (hcoord j he).symm)
    have hmin : (sep x y).card ≤ (sep x (majority x y z)).card :=
      hd.trans_le (Nat.find_min' hex ⟨_, _, hx, h, rfl⟩)
    have he := eq_of_subset_of_card_le hsub hmin
    have hn : x i ≠ majority x y z i := sep_iff.mp (he ▸ sep_iff.mpr hi : i ∈ sep x (majority x y z))
    rw [hzi] at hn
    have heq : z i = y i := by
      revert hi hn
      cases x i <;> cases y i <;> cases z i <;> decide
    simp [value, heq]

theorem unique_bit [Fintype X] {F : CNF (X ⊕ A)} (hw : Width F 2)
    (hu : Unique F) (a : A) :
    ∃ l : Atom X, ∀ (x : Assignment X) (y : Assignment A),
      Sat F (Sum.elim x y) → value x l = y a := by
  let R : Assignment X → Bool → Prop :=
    fun x b => ∃ y : Assignment A, Sat F (Sum.elim x y) ∧ y a = b
  have h1 : ∀ x b c, R x b → R x c → b = c := by
    rintro x _ _ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
    exact congrFun (hu x y z hy hz) a
  have h2 : ∀ x y z b, R x false → R y true → R z b → R (majority x y z) b := by
    rintro x y z b ⟨u,hu,hua⟩ ⟨v,hv,hva⟩ ⟨w,hw',hwa⟩
    refine ⟨majority u v w, ?_, by simp [majority, mb, hua, hva, hwa]⟩
    rw [show Sum.elim (majority x y z) (majority u v w) =
        majority (Sum.elim x u) (Sum.elim y v) (Sum.elim z w) by
      funext i; cases i <;> rfl]
    exact maj_sat hw hu hv hw'
  obtain ⟨l, hl⟩ := maj_bit R h1 h2
  exact ⟨l, fun x y h => hl x _ ⟨y,h,rfl⟩⟩

/-- The projection of any uniquely extensible signed 2-CNF admits an ordinary
2-CNF with at most as many clauses, even with an empty domain. -/
theorem eliminate_unique [Fintype X] {F : CNF (X ⊕ A)}
    (hw : Width F 2) (hu : Unique F) :
    ∃ G : CNF X, Width G 2 ∧ G.card ≤ F.card ∧ ∀ x, Sat G x ↔ x ∈ Proj F := by
  choose l hl using unique_bit hw hu
  let σ : X ⊕ A → Atom X := Sum.elim (fun i => .inr (i,true)) l
  refine ⟨_, hw.subst σ, subst_card F σ, fun x => ?_⟩
  rw [subst_sat]
  have he : (fun v => value x (σ v)) = Sum.elim x (fun a => value x (l a)) := by
    funext v
    cases v <;> simp [σ, value]
  rw [he]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨y,hy⟩
    rwa [show (fun a => value x (l a)) = y from funext fun a => hl a x y hy]

/-! ## Weighted simultaneous shattering on an arbitrary alphabet -/

namespace Slots

variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]

def Fits (s : Finset I) (u w : I → L) : Prop := ∀ i ∉ s, w i = u i

def setAt (u : I → L) (J : Finset I) (a : ↥J → L) : I → L :=
  fun i => if h : i ∈ J then a ⟨i,h⟩ else u i

def stars (u : I → L) (s : Finset I) (z : L) : I → L :=
  fun i => if i ∈ s then z else u i

def wt (p : L → ℝ) (w : I → L) : ℝ := ∏ i, p (w i)

def mass (p : L → ℝ) (W : Finset (I → L)) (s : Finset I) (u : I → L) : ℝ :=
  ∑ w ∈ W, if Fits s u w then wt p w else 0

def Shatters (A : Finset (I → L)) (T : Finset L) (d : ℕ) (s : Finset I) (u : I → L) : Prop :=
  ∀ J ⊆ s, J.card ≤ d → ∀ a : ↥J → L, (∀ i, a i ∈ T) →
    ∃ w ∈ A, Fits (s \ J) (setAt u J a) w

variable {p p' : L → ℝ} {s J : Finset I} {u : I → L}

omit [Fintype L] [DecidableEq I] [DecidableEq L] in
theorem wt_nonneg (hp : ∀ l, 0 ≤ p l) (w : I → L) : 0 ≤ wt p w :=
  prod_nonneg fun _ _ => hp _

omit [Fintype L] [DecidableEq I] [DecidableEq L] in
theorem mass_nonneg (hp : ∀ l, 0 ≤ p l) (W : Finset (I → L)) (s : Finset I)
    (u : I → L) : 0 ≤ mass p W s u := by
  apply sum_nonneg
  intro w _
  split
  · exact wt_nonneg hp _
  · exact le_rfl

omit [DecidableEq L] in
theorem mass_le (hp : ∀ l, 0 ≤ p l) (W : Finset (I → L)) (s : Finset I)
    (u : I → L) : mass p W s u ≤ mass p univ s u := by
  apply sum_le_univ_sum_of_nonneg
  intro w
  split
  · exact wt_nonneg hp _
  · exact le_rfl

theorem mass_all (ht : ∑ l, p l = 1) (s : Finset I) (u : I → L) :
    mass p univ s u = ∏ i, if i ∈ s then 1 else p (u i) := by
  let f := fun i l => if i ∈ s then p l else if u i = l then p l else 0
  have he : ∀ i, (∑ l, f i l) = if i ∈ s then 1 else p (u i) := by
    intro i
    by_cases hi : i ∈ s <;> simp [f, hi, ht]
  rw [← show (∏ i, ∑ l, f i l) = ∏ i, if i ∈ s then 1 else p (u i) by
    exact prod_congr rfl fun i _ => he i, Fintype.prod_sum]
  apply sum_congr rfl
  intro w _
  by_cases h : Fits s u w
  · rw [if_pos h]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [f,hi]
    · simp [f,hi,h i hi]
  · rw [if_neg h]
    unfold Fits at h
    push Not at h
    obtain ⟨i, hi, he⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [f,hi,Ne.symm he])).symm

omit [Fintype I] [Fintype L] [DecidableEq L] in
theorem fits_child (hJ : J ⊆ s) (u w : I → L) (a : ↥J → L) :
    Fits (s \ J) (setAt u J a) w ↔ Fits s u w ∧ (fun i : ↥J => w i) = a := by
  constructor
  · intro h
    constructor
    · intro i hi
      have hj : i ∉ J := fun hj => hi (hJ hj)
      simpa [setAt, hj] using h i (by simp [hi])
    · funext i
      simpa [setAt] using h i.val (by simp)
  · rintro ⟨h,rfl⟩ i hi
    by_cases hj : i ∈ J
    · simp [setAt, hj]
    · simpa [setAt, hj] using h i (by simpa [hj] using hi)

theorem split_mass (hJ : J ⊆ s) (p : L → ℝ) (W : Finset (I → L)) (u : I → L) :
    (∑ a : ↥J → L, mass p W (s \ J) (setAt u J a)) = mass p W s u := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : Fits s u w <;> simp [fits_child hJ, h]

theorem child_lower (hp : ∀ l, 0 ≤ p l) (ht : ∑ l, p l = 1)
    (hJ : J ⊆ s) (u : I → L) (a : ↥J → L)
    {m : ℝ} (hm : 0 ≤ m) (ha : ∀ i, m ≤ p (a i)) :
    m^J.card * mass p univ s u ≤ mass p univ (s \ J) (setAt u J a) := by
  rw [mass_all ht, mass_all ht]
  have hmJ : (∏ i, if i ∈ J then m else 1) = m ^ J.card := by
    rw [prod_ite_mem univ J (fun _ => m)]
    simp
  rw [← hmJ, ← prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    apply mul_nonneg
    · split <;> positivity
    · split
      · exact zero_le_one
      · exact hp _
  · intro i _
    by_cases hi : i ∈ J
    · simpa [hi, hJ hi, setAt] using ha ⟨i,hi⟩
    · simp [hi, setAt]

theorem charge_stars (hp : ∀ l, 0 ≤ p l) (ht : ∑ l, p l = 1)
    (hp' : ∀ l, p l ≤ p' l) (E : Finset (I → L)) {z : L} {g : ℝ}
    (hg : 1 ≤ g) (hz : g ≤ p' z) (he : stars u s z ∈ E) {r : ℕ} (hr : r ≤ s.card) :
    g ^ r * mass p univ s u ≤ mass p' E s u := by
  have hg0 := zero_le_one.trans hg
  have hfit : Fits s u (stars u s z) := fun i hi => by simp [stars,hi]
  calc
    _ ≤ g^s.card * mass p univ s u :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg hr) (mass_nonneg hp _ _ _)
    _ ≤ wt p' (stars u s z) := by
      have hgJ : (∏ i, if i ∈ s then g else 1) = g ^ s.card := by
        rw [prod_ite_mem univ s (fun _ => g)]
        simp
      rw [mass_all ht, ← hgJ, ← prod_mul_distrib]
      apply prod_le_prod
      · intro i _
        by_cases hi : i ∈ s
        · simpa [hi] using hg0
        · simpa [hi] using hp (u i)
      · intro i _
        by_cases hi : i ∈ s
        · simpa [hi,stars] using hz
        · simpa [hi,stars] using hp' (u i)
    _ = (if Fits s u (stars u s z) then wt p' (stars u s z) else 0) :=
      (if_pos hfit).symm
    _ ≤ _ := single_le_sum (f := fun w => if Fits s u w then wt p' w else 0)
      (by
        intro w _
        split
        · exact wt_nonneg (fun l => (hp l).trans (hp' l)) _
        · exact le_rfl) he

/-- The error charge is never duplicated. Splitting on J partitions both the
proper and the erroneous words. On a missing child only the proper contribution
vanishes. At a shallow shattered node the starred word pays for the whole node. -/
theorem shattering_bound (A E : Finset (I → L)) (T : Finset L) (d r : ℕ) (z : L)
    (hp : ∀ l, 0 ≤ p l) (ht : ∑ l, p l = 1)
    (hp' : ∀ l, p l ≤ p' l) {m g b : ℝ} (hg : 1 ≤ g) (hz : g ≤ p' z)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (hmT : ∀ l ∈ T, m ≤ p l)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hbd : 1 - m^d ≤ b^d)
    (hstar : ∀ s u, r < s.card → Shatters A T d s u → stars u s z ∈ E)
    (s : Finset I) (u : I → L) :
    mass p A s u ≤ b^(s.card - r) * mass p univ s u + mass p' E s u / g^r := by
  have hg0 : 0 < g := zero_lt_one.trans_le hg
  have hpn : ∀ l, 0 ≤ p' l := fun l => (hp l).trans (hp' l)
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    have hmn := mass_nonneg hp univ s u
    have hme := mass_nonneg hpn E s u
    have hnn : 0 ≤ b^(s.card-r) * mass p univ s u := by positivity
    by_cases hr : s.card ≤ r
    · rw [Nat.sub_eq_zero_of_le hr, pow_zero,one_mul]
      exact (mass_le hp _ _ _).trans (le_add_of_nonneg_right (by positivity))
    by_cases hne : ∃ w ∈ A, Fits s u w
    case neg =>
      have he : mass p A s u = 0 := sum_eq_zero fun w hw =>
        if_neg fun hw' => hne ⟨w,hw,hw'⟩
      rw [he]
      exact add_nonneg hnn (by positivity)
    by_cases hsh : Shatters A T d s u
    · have hc := charge_stars hp ht hp' E hg hz (hstar s u (lt_of_not_ge hr) hsh)
        (le_of_not_ge hr)
      refine (mass_le hp _ _ _).trans (le_add_of_nonneg_of_le hnn ?_)
      exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
    unfold Shatters at hsh
    push Not at hsh
    obtain ⟨J,hJ,hjd,a,ha,hmiss⟩ := hsh
    have hjpos : 0 < J.card := by
      by_contra! hj
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hj)
      subst J
      obtain ⟨w,hw,h⟩ := hne
      apply hmiss w hw
      simpa [Fits,setAt] using h
    have hjlt : s \ J ⊂ s := by
      refine ssubset_iff_of_subset sdiff_subset |>.mpr ?_
      obtain ⟨i,hi⟩ := card_pos.mp hjpos
      exact ⟨i,hJ hi,by simp [hi]⟩
    have hzero : mass p A (s \ J) (setAt u J a) = 0 :=
      sum_eq_zero fun w hw => if_neg (hmiss w hw)
    let R := (univ : Finset (↥J → L)).erase a
    have hsplit : ∀ (q : L → ℝ) (W : Finset (I → L)),
        (∑ v ∈ R, mass q W (s \ J) (setAt u J v)) =
        mass q W s u - mass q W (s \ J) (setAt u J a) := by
      intro q W
      unfold R
      rw [sum_erase_eq_sub (mem_univ a), split_mass hJ]
    let f := (s \ J).card - r
    have hf : b^f * (mass p univ s u - mass p univ (s \ J) (setAt u J a)) ≤
        b^(s.card-r) * mass p univ s u := by
      have hc := child_lower hp ht hJ u a hm (fun i => hmT _ (ha i))
      have hc' := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hm hm1 hjd) hmn
      have hd : s.card - r ≤ f + d := by
        unfold f
        rw [card_sdiff_of_subset hJ]
        omega
      calc
        _ ≤ b^f * (b^d * mass p univ s u) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 := mul_le_mul_of_nonneg_right hbd hmn
          linarith
        _ = b^(f+d) * mass p univ s u := by rw [pow_add, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb hb1 hd) hmn
    calc
      _ = ∑ v ∈ R, mass p A (s \ J) (setAt u J v) := by rw [hsplit, hzero,sub_zero]
      _ ≤ ∑ v ∈ R, (b^f * mass p univ (s \ J) (setAt u J v) +
            mass p' E (s \ J) (setAt u J v) / g^r) :=
        sum_le_sum fun v _ => ih _ hjlt (setAt u J v)
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← sum_div, hsplit, hsplit]
        exact add_le_add hf (div_le_div_of_nonneg_right
          (sub_le_self _ (mass_nonneg hpn _ _ _)) (by positivity))

theorem weighted_bound (A E : Finset (I → L)) (T : Finset L) (d r : ℕ) (z : L)
    (hp : ∀ l, 0 ≤ p l) (ht : ∑ l, p l = 1)
    (hp' : ∀ l, p l ≤ p' l) {m g b : ℝ} (hg : 1 ≤ g) (hz : g ≤ p' z)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (hmT : ∀ l ∈ T, m ≤ p l)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hbd : 1 - m^d ≤ b^d)
    (hstar : ∀ s u, r < s.card → Shatters A T d s u → stars u s z ∈ E) :
    (∑ w ∈ A, wt p w) ≤ b^(Fintype.card I - r) + (∑ w ∈ E, wt p' w) / g^r := by
  have h := shattering_bound A E T d r z hp ht hp' hg hz hm hm1 hmT hb hb1 hbd hstar
    univ (fun _ => z)
  rw [mass_all ht] at h
  simpa [mass,Fits] using h

/-! ## Signed clauses on the free slots after freezing the other variables -/

variable {K : Type*} [Fintype K] [DecidableEq K]

def maximalProper (K : Type*) [Fintype K] [DecidableEq K] : Finset (Finset K) :=
  univ.image (fun a : K => univ.erase a)

def decode (x : Assignment V) (w : I → Finset K) : Assignment (V ⊕ (I × K)) :=
  Sum.elim x fun ia => if ia.2 ∈ w ia.1 then false else true

def touches (C : Clause (V ⊕ (I × K))) : Finset I :=
  univ.filter fun i => ∃ a, (Sum.inr (i,a),true) ∈ C

def Local (F : CNF (V ⊕ (I × K))) (x : Assignment V) (d : ℕ) : Prop :=
  ∀ C ∈ F, (∀ v, (Sum.inl v,true) ∈ C → x v = false) →
    (touches C).card ≤ d ∧ ∀ i ∈ touches C, ∃ a, (Sum.inr (i,a),true) ∉ C

theorem star_sat {F : CNF (V ⊕ (I × K))} {x : Assignment V} {d : ℕ}
    (hl : Local F x d) {A : Finset (I → Finset K)}
    (ha : ∀ w ∈ A, Sat F (decode x w)) {s : Finset I} {u : I → Finset K}
    (hs : Shatters A (maximalProper K) d s u) :
    Sat F (decode x (stars u s univ)) := by
  intro C hc
  by_contra hn
  have hfix : ∀ v, (Sum.inl v,true) ∈ C → x v = false := by
    intro v hv
    cases h : x v
    · rfl
    · exact (hn ⟨(.inl v,true), hv,h⟩).elim
  obtain ⟨hd, hmiss⟩ := hl C hc hfix
  let J := s ∩ touches C
  have hj : J ⊆ s := inter_subset_left
  have hj' : J ⊆ touches C := inter_subset_right
  choose f hf using fun i : ↥J => hmiss i (hj' i.property)
  let a := fun i : ↥J => (univ : Finset K).erase (f i)
  obtain ⟨w, hw, hfit⟩ := hs J hj ((card_le_card hj').trans hd) a
    (fun i => mem_image.mpr ⟨_,mem_univ (f i),rfl⟩)
  obtain ⟨hfix', hpat⟩ := (fits_child hj u w a).mp hfit
  obtain ⟨⟨v,b⟩, hv, hb⟩ := ha w hw C hc
  refine hn ⟨(v,b),hv,?_⟩
  cases v with
  | inl v => exact hb
  | inr ia =>
    obtain ⟨i,t⟩ := ia
    by_cases hi : i ∈ s
    case neg => simpa [decode, stars, hi, hfix' i hi] using hb
    cases b
    · simp [decode,stars,hi]
    · have ht : i ∈ touches C := mem_filter.mpr ⟨mem_univ i, t,hv⟩
      let j : ↥J := ⟨i, mem_inter.mpr ⟨hi,ht⟩⟩
      have hwj : w i = univ.erase (f j) := congrFun hpat j
      have hne : t ≠ f j := by
        intro he
        subst t
        exact hf j hv
      have hwt : t ∈ w i := by simp [hwj,hne]
      simp [decode,hwt] at hb

def bad (F : CNF (V ⊕ (I × K))) (x : Assignment V) : Finset (I → Finset K) :=
  univ.filter fun w => Sat F (decode x w) ∧ ∃ i, w i = univ

def good (F : CNF (V ⊕ (I × K))) (x : Assignment V) : Finset (I → Finset K) :=
  univ.filter fun w => Sat F (decode x w) ∧ ∀ i, w i ≠ univ

/-- The finite legal/error tradeoff on an arbitrary collection of free slots.
Only the positive literals of live clauses are constrained. -/
theorem signed_bound {F : CNF (V ⊕ (I × K))} {x : Assignment V} {d : ℕ}
    (hl : Local F x d) (r : ℕ)
    {p p' : Finset K → ℝ} (hp : ∀ l, 0 ≤ p l) (ht : ∑ l, p l = 1)
    (hp' : ∀ l, p l ≤ p' l) {m g b : ℝ} (hg : 1 ≤ g) (hz : g ≤ p' univ)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) (hmT : ∀ a : K, m ≤ p (univ.erase a))
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hbd : 1 - m^d ≤ b^d) :
    (∑ w ∈ good F x, wt p w) ≤ b^(Fintype.card I - r) +
      (∑ w ∈ bad F x, wt p' w) / g^r := by
  refine weighted_bound _ _ (maximalProper K) d r univ hp ht hp' hg hz hm hm1
    ?_ hb hb1 hbd ?_
  · intro l hl
    obtain ⟨a,_,rfl⟩ := mem_image.mp hl
    exact hmT a
  · intro s u hr hs
    obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le r).trans_lt hr)
    exact mem_filter.mpr ⟨mem_univ _, star_sat hl
      (fun _ hw => (mem_filter.mp hw).2.1) hs, i, by simp [stars,hi]⟩

end Slots

/-! ## Hall reduction for unbounded widths and arbitrary witnesses -/

def incident (F : CNF (X ⊕ A)) (S : Finset A) : CNF (X ⊕ A) :=
  F.filter fun C => ∃ a ∈ S, ∃ b, (Sum.inr a,b) ∈ C

theorem incident_nonempty {F : CNF (X ⊕ A)} {S : Finset A}
    (ha : S ⊆ active F) (hne : S.Nonempty) : (incident F S).Nonempty := by
  obtain ⟨a,ha'⟩ := hne
  obtain ⟨C,hc,hmem⟩ := mem_biUnion.mp (mem_toRight.mp (ha ha'))
  obtain ⟨⟨v,b⟩,hl,hv⟩ := mem_image.mp hmem
  change v = .inr a at hv
  subst v
  exact ⟨C, mem_filter.mpr ⟨hc,a,ha',b,hl⟩⟩

theorem minimal_hall {F : CNF (X ⊕ A)} {S : Finset A}
    (hs : S ⊆ active F) (hc : (incident F S).card ≤ S.card)
    (hmin : ∀ T ⊆ active F, T.Nonempty → (incident F T).card ≤ T.card → S.card ≤ T.card) :
    ∃ e : ↥(incident F S) → A, Function.Injective e ∧
      ∀ C, e C ∈ S ∧ ∃ b, (Sum.inr (e C),b) ∈ C.val := by
  let t : ↥(incident F S) → Finset A :=
    fun C => S.filter fun a => ∃ b, (Sum.inr a,b) ∈ C.val
  have hall : ∀ J : Finset ↥(incident F S), J.card ≤ (J.biUnion t).card := by
    intro J
    by_contra! hj
    let U := J.biUnion t
    let D := J.image Subtype.val
    have hd : D ⊆ incident F S := by
      intro C hC
      obtain ⟨C,_,rfl⟩ := mem_image.mp hC
      exact C.property
    have hdc : D.card = J.card := card_image_of_injective _ Subtype.val_injective
    have hus : U ⊆ S := by
      intro a hu
      obtain ⟨C,_,hat⟩ := mem_biUnion.mp hu
      exact (mem_filter.mp hat).1
    have hu : U.Nonempty := by
      obtain ⟨C,hC⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hj)
      obtain ⟨a,ha,hl⟩ := (mem_filter.mp C.property).2
      exact ⟨a,mem_biUnion.mpr ⟨C,hC,mem_filter.mpr ⟨ha,hl⟩⟩⟩
    have ht : incident F (S \ U) ⊆ incident F S \ D := by
      intro C hC
      obtain ⟨hCF,a,hau,b,hl⟩ := mem_filter.mp hC
      obtain ⟨has,hnu⟩ := mem_sdiff.mp hau
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hCF,a,has,b,hl⟩, ?_⟩
      intro hD
      obtain ⟨C,hjC,rfl⟩ := mem_image.mp hD
      exact hnu (mem_biUnion.mpr ⟨C,hjC,mem_filter.mpr ⟨has,b,hl⟩⟩)
    have hlt : U.card < J.card := hj
    have hjc := card_le_card hd
    have huv := card_pos.mpr hu
    have hne : (S \ U).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hus]
      omega
    have hle : (incident F (S \ U)).card ≤ (S \ U).card := by
      refine (card_le_card ht).trans ?_
      rw [card_sdiff_of_subset hd, card_sdiff_of_subset hus]
      omega
    have hm := hmin _ (sdiff_subset.trans hs) hne hle
    rw [card_sdiff_of_subset hus] at hm
    omega
  obtain ⟨e,he,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨e,he,fun C => mem_filter.mp (h C)⟩

theorem delete_matched {F : CNF (X ⊕ A)} {S : Finset A}
    (e : ↥(incident F S) → A) (he : Function.Injective e)
    (h : ∀ C, e C ∈ S ∧ ∃ b, (Sum.inr (e C),b) ∈ C.val) :
    Proj (F \ incident F S) = Proj F := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    choose b hb using fun C => (h C).2
    let z := fun a => if a ∈ S then Function.extend e b y a else y a
    refine ⟨z, ?_⟩
    intro C hc
    by_cases hC : C ∈ incident F S
    · let D : ↥(incident F S) := ⟨C,hC⟩
      refine ⟨(.inr (e D), b D),hb D, ?_⟩
      change z (e D) = b D
      simp [z,(h D).1,he.extend_apply]
    · obtain ⟨⟨v,l⟩,hl,hv⟩ := hy C (mem_sdiff.mpr ⟨hc,hC⟩)
      refine ⟨(v,l), hl, ?_⟩
      cases v with
      | inl _ => exact hv
      | inr a =>
        have ha : a ∉ S := fun ha => hC (mem_filter.mpr ⟨hc,a,ha,l,hl⟩)
        simpa [z,ha] using hv
  · rintro ⟨y,hy⟩
    exact ⟨y, fun C hC => hy C (mem_sdiff.mp hC).1⟩

/-- Removing whole sets of independently satisfiable clauses produces a
subformula whose active witness count is strictly less than its clause count
unless no clauses remain. There is no assumption on width or on |A|. -/
theorem prune_witnesses (F : CNF (X ⊕ A)) :
    ∃ G ⊆ F, Proj G = Proj F ∧ ((active G).card < G.card ∨ G = ∅) := by
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    by_cases hf : (active F).card < F.card ∨ F = ∅
    · exact ⟨F,Subset.rfl,rfl,hf⟩
    push Not at hf
    let R := (active F).powerset.filter fun S =>
      S.Nonempty ∧ (incident F S).card ≤ S.card
    have hR : R.Nonempty := by
      have hne : (active F).Nonempty :=
        card_pos.mp ((card_pos.mpr hf.2).trans_le hf.1)
      exact ⟨active F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hne,
        (card_filter_le _ _).trans hf.1⟩⟩
    obtain ⟨S,hS,hmin⟩ := exists_min_image R Finset.card hR
    obtain ⟨hs,hne,hc⟩ := mem_filter.mp hS
    have ha := mem_powerset.mp hs
    obtain ⟨e,he,h⟩ := minimal_hall ha hc
      (fun T ht ht' ht'' => hmin T (mem_filter.mpr ⟨mem_powerset.mpr ht,ht',ht''⟩))
    have hlt : F \ incident F S ⊂ F := by
      obtain ⟨C,hC⟩ := incident_nonempty ha hne
      exact (ssubset_iff_of_subset sdiff_subset).mpr
        ⟨C,(mem_filter.mp hC).1, by simp [hC]⟩
    obtain ⟨G,hg,hp,hc'⟩ := ih _ hlt
    exact ⟨G,hg.trans sdiff_subset,hp.trans (delete_matched e he h),hc'⟩

theorem in_dictionary_pruned [Fintype X] (F : CNF (X ⊕ A)) {k p : ℕ}
    (hw : Width F k) (hp : F.card ≤ p) :
    Proj F ∈ dictionary X (p-1) k p := by
  obtain ⟨G,hg,hproj,h⟩ := prune_witnesses F
  have hgp := (card_le_card hg).trans hp
  rw [← hproj]
  apply in_dictionary G (fun C hc => hw C (hg hc)) hgp
  rcases h with h | rfl
  · omega
  · rw [show active (∅ : CNF (X ⊕ A)) = ∅ by ext a; simp [active]]
    simp

end

end Flagship.Projected
