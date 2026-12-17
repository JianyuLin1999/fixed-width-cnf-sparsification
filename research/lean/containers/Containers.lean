import Mathlib

/-!
# Deletion witnesses for small links and signed partitions

We isolate the terminal law and the deterministic container routing as explicit
input data. The local link estimate below uses no bound on degrees as a premise.
All expectations are sums over finite spaces.
-/

noncomputable section
namespace Flagship.Containers
open Finset
open scoped Classical

abbrev Graph (V : Type*) := Finset (Finset V)

variable {V : Type*}

/-- A set avoids every edge of the graph. -/
def Legal (G : Graph V) (Y : Finset V) : Prop := ∀ E ∈ G, ¬ E ⊆ Y

theorem Legal.mono {G : Graph V} {X Y : Finset V}
    (h : Legal G Y) (hs : X ⊆ Y) : Legal G X :=
  fun E he ht => h E he (ht.trans hs)

def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem mark_true {P : Prop} (hp : P) : mark P = 1 := if_pos hp
@[simp] theorem mark_false {P : Prop} (hp : ¬P) : mark P = 0 := if_neg hp

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by
  unfold mark
  split <;> norm_num

theorem sum_mark {X : Type*} (s : Finset X) (P : X → Prop) [DecidablePred P] :
    (∑ x ∈ s, mark (P x)) = ((s.filter P).card : ℝ) := by
  have h' := Finset.sum_filter (s := s) P (fun _ => (1 : ℝ))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h'
  rw [h']
  exact Finset.sum_congr rfl (fun x _ => by by_cases hx : P x <;> simp [hx])

variable [Fintype V]

def avg (μ f : Finset V → ℝ) : ℝ := ∑ Y, μ Y * f Y

theorem avg_add (μ f g : Finset V → ℝ) :
    avg μ (fun Y => f Y + g Y) = avg μ f + avg μ g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

theorem avg_scale (μ : Finset V → ℝ) (a : ℝ) (f : Finset V → ℝ) :
    avg μ (fun Y => a * f Y) = a * avg μ f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem avg_sum {X : Type*} (μ : Finset V → ℝ) (s : Finset X)
    (f : X → Finset V → ℝ) :
    avg μ (fun Y => ∑ x ∈ s, f x Y) = ∑ x ∈ s, avg μ (f x) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_mono {μ f g : Finset V → ℝ} (hn : ∀ Y, 0 ≤ μ Y) (h : ∀ Y, f Y ≤ g Y) :
    avg μ f ≤ avg μ g :=
  Finset.sum_le_sum (fun Y _ => mul_le_mul_of_nonneg_left (h Y) (hn Y))

theorem avg_const {μ : Finset V → ℝ} (h : ∑ Y, μ Y = 1) (c : ℝ) :
    avg μ (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, h, one_mul]

variable [DecidableEq V]

/-- Probability of a failed insertion. -/
def deficit (G : Graph V) (μ : Finset V → ℝ) (A : Finset V) : ℝ :=
  avg μ fun Y => mark (¬ Legal G (Y ∪ A))

/-- The single-site balance equation follows from independent Bernoulli weights
conditioned on legality. The final two fields are the proper-face estimates (9)
of the paper. They concern no witnesses or codegrees. -/
structure Terminal (G : Graph V) (μ : Finset V → ℝ) (p β : ℝ) : Prop where
  nonneg : ∀ Y, 0 ≤ μ Y
  total : ∑ Y, μ Y = 1
  supported : ∀ Y, ¬ Legal G Y → μ Y = 0
  balance : ∀ (Y : Finset V) (u : V), u ∉ Y → Legal G (insert u Y) →
    μ (insert u Y) = p * (μ Y + μ (insert u Y))
  ppos : 0 < p
  beta : 0 ≤ β
  stop : ∀ E ∈ G, ∀ U : Finset V, U.Nonempty → U ⊂ E →
    deficit G μ U ≤ β * U.card
  rank : ∀ E ∈ G, β * E.card ≤ 1/8

variable {G : Graph V} {μ : Finset V → ℝ} {p β : ℝ}

/-- Swapping one coordinate twice is the identity on the full probability space. -/
private def swapAt (u : V) (Y : Finset V) : Finset V :=
  if u ∈ Y then Y.erase u else insert u Y

omit [Fintype V] in
private theorem swap_twice (u : V) (Y : Finset V) : swapAt u (swapAt u Y) = Y := by
  by_cases hu : u ∈ Y
  · simp [swapAt, hu, Finset.insert_erase hu]
  · simp [swapAt, hu]

private theorem sum_swap (u : V) (f : Finset V → ℝ) :
    (∑ Y, f (swapAt u Y)) = ∑ Y, f Y := by
  exact Fintype.sum_equiv (⟨swapAt u, swapAt u, swap_twice u, swap_twice u⟩ : Finset V ≃ Finset V) _ _
    (fun _ => rfl)

private theorem insert_one (h : Terminal G μ p β) (u : V) (P : Finset V → Prop)
    (hp : ∀ Y, P Y → u ∈ Y ∧ Legal G Y) :
    avg μ (fun Y => mark (P Y)) = p * avg μ (fun Y => mark (P (insert u Y))) := by
  let f : Finset V → ℝ := fun Y => μ Y * mark (P Y)
  let g : Finset V → ℝ := fun Y => μ Y * mark (P (insert u Y))
  have hpair : ∀ Y, u ∉ Y → f Y + f (insert u Y) = p * (g Y + g (insert u Y)) := by
    intro Y hy
    have hno : ¬P Y := fun he => hy (hp Y he).1
    by_cases hi : P (insert u Y)
    · simpa only [f, g, mark_true hi, mark_false hno, insert_idem, mul_zero,
        zero_add, mul_one] using h.balance Y u hy (hp _ hi).2
    · simp [f, g, hno, hi]
  have hall : ∀ Y, f Y + f (swapAt u Y) = p * (g Y + g (swapAt u Y)) := by
    intro Y
    by_cases hu : u ∈ Y
    · have hh := hpair (Y.erase u) (Finset.notMem_erase u Y)
      rw [Finset.insert_erase hu, add_comm, add_comm (g _)] at hh
      simpa only [swapAt, if_pos hu] using hh
    · simpa only [swapAt, if_neg hu] using hpair Y hu
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun Y _ => hall Y)
  rw [Finset.sum_add_distrib, sum_swap, ← Finset.mul_sum, Finset.sum_add_distrib,
      sum_swap] at ht
  change (∑ Y, f Y) = p * ∑ Y, g Y
  linarith

/-- Insertion identity for an arbitrary event supported on legal sets containing F. -/
theorem insert_event (h : Terminal G μ p β) (F : Finset V) (P : Finset V → Prop)
    (hp : ∀ Y, P Y → F ⊆ Y ∧ Legal G Y) :
    avg μ (fun Y => mark (P Y)) = p ^ F.card * avg μ (fun Y => mark (P (Y ∪ F))) := by
  induction F using Finset.induction_on generalizing P with
  | empty => simp
  | @insert u F hu ih =>
    have h1 : ∀ Y, P Y → u ∈ Y ∧ Legal G Y := by
      intro Y hY
      exact ⟨(hp Y hY).1 (Finset.mem_insert_self _ _), (hp Y hY).2⟩
    have h2 : ∀ Y, P (insert u Y) → F ⊆ Y ∧ Legal G Y := by
      intro Y hY
      obtain ⟨hF,hl⟩ := hp _ hY
      refine ⟨?_, hl.mono (Finset.subset_insert _ _)⟩
      intro v hv
      rcases Finset.mem_insert.mp (hF (Finset.mem_insert_of_mem hv)) with rfl | hmem
      · exact (hu hv).elim
      · exact hmem
    rw [insert_one h u P h1, ih (fun Y => P (insert u Y)) h2, card_insert_of_notMem hu,
        pow_succ', mul_assoc]
    simp [Finset.union_insert]

theorem contains_le (h : Terminal G μ p β) (F : Finset V) :
    avg μ (fun Y => mark (F ⊆ Y)) ≤ p^F.card := by
  let P := fun Y => F ⊆ Y ∧ Legal G Y
  have he : avg μ (fun Y => mark (F ⊆ Y)) = avg μ (fun Y => mark (P Y)) := by
    apply Finset.sum_congr rfl
    intro Y _
    by_cases hl : Legal G Y
    · simp [P, hl]
    · simp [h.supported Y hl]
  rw [he, insert_event h F P (fun _ hp => hp)]
  apply mul_le_of_le_one_right (pow_pos h.ppos _).le
  refine (avg_mono h.nonneg (g := fun _ => 1) ?_).trans (avg_const h.total 1).le
  intro Y
  unfold mark
  split <;> norm_num

theorem deficit_le_one (h : Terminal G μ p β) (A : Finset V) :
    deficit G μ A ≤ 1 := by
  unfold deficit
  refine (avg_mono h.nonneg (g := fun _ => 1) ?_).trans (avg_const h.total 1).le
  intro Y
  unfold mark
  split <;> norm_num

theorem deficit_small (h : Terminal G μ p β) {E U : Finset V}
    (he : E ∈ G) (hu : U.Nonempty) (hs : U ⊂ E) : deficit G μ U ≤ 1/8 := by
  refine (h.stop E he U hu hs).trans ((mul_le_mul_of_nonneg_left ?_ h.beta).trans (h.rank E he))
  exact_mod_cast Finset.card_le_card hs.1

/-- For counting keep the original edge E. Its link member is E \ A. -/
def link (G : Graph V) (A : Finset V) (d : ℕ) : Graph V :=
  G.filter fun E => A ⊆ E ∧ E.card = A.card + d

def load (G : Graph V) (p : ℝ) (A : Finset V) (d : ℕ) : ℝ :=
  (link G A d).card * p^d

def good (G : Graph V) (A E Y : Finset V) : Finset V :=
  (E \ A).filter fun u => Legal G ((Y ∪ E).erase u)

def Witness (G : Graph V) (A E Y : Finset V) : Prop :=
  Legal G Y ∧ E \ A ⊆ Y ∧ (E \ A).card ≤ 2 * (good G A E Y).card

section Deterministic
omit [Fintype V]

@[simp] theorem mem_link {A E : Finset V} {d : ℕ} :
    E ∈ link G A d ↔ E ∈ G ∧ A ⊆ E ∧ E.card = A.card + d := by
  simp [link]

theorem diff_size {A E : Finset V} {d : ℕ} (he : E ∈ link G A d) :
    (E \ A).card = d := by
  obtain ⟨_, hs, hc⟩ := mem_link.mp he
  rw [Finset.card_sdiff_of_subset hs, hc, Nat.add_sub_cancel_left]

theorem Witness.blocks {A E Y : Finset V} (h : Witness G A E Y) (he : E ∈ G) :
    ¬ Legal G (Y ∪ A) := by
  intro hl
  apply hl E he
  intro v hv
  by_cases ha : v ∈ A
  · exact Finset.mem_union_right _ ha
  · exact Finset.mem_union_left _ (h.2.1 (Finset.mem_sdiff.mpr ⟨hv,ha⟩))

/-- Every allowed deletion in the first edge belongs to the second link member.
Only containment of the second link member is used. -/
theorem Witness.half_overlap {A E E' Y : Finset V}
    (h : Witness G A E Y) (he' : E' ∈ G) (hF' : E' \ A ⊆ Y) (ha : A ⊆ E) :
    (E \ A).card ≤ 2 * ((E \ A) ∩ (E' \ A)).card := by
  apply h.2.2.trans
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro u hu
  obtain ⟨huF,hl⟩ := Finset.mem_filter.mp hu
  refine Finset.mem_inter.mpr ⟨huF, Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp huF).2⟩⟩
  by_contra hu'
  apply hl E' he'
  intro v hv
  refine Finset.mem_erase.mpr ⟨fun hve => hu' (hve ▸ hv), ?_⟩
  by_cases hvA : v ∈ A
  · exact Finset.mem_union_right _ (ha hvA)
  · exact Finset.mem_union_left _ (hF' (Finset.mem_sdiff.mpr ⟨hv,hvA⟩))

/-- A pointwise union bound counting failures instead of discarding an
entire link member when a small number of deletions fail. -/
theorem deletion_count (G : Graph V) (A E Y : Finset V) :
    ((E \ A).card : ℝ) ≤
      ((E \ A).card : ℝ) * mark (Witness G A E (Y ∪ (E \ A))) +
      ((E \ A).card : ℝ) * mark (¬ Legal G (Y ∪ (E \ A))) +
      2 * ∑ u ∈ E \ A, mark (¬ Legal G (Y ∪ E.erase u)) := by
  let F := E \ A
  let P (u : V) := Legal G (Y ∪ E.erase u)
  have hh : F.filter P ⊆ good G A E (Y ∪ F) := by
    intro u hu
    obtain ⟨huF,hl⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨huF, hl.mono ?_⟩
    intro v hv
    obtain ⟨hne,hv'⟩ := Finset.mem_erase.mp hv
    rcases Finset.mem_union.mp hv' with h | h
    · rcases Finset.mem_union.mp h with h1 | h1
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨hne, (Finset.mem_sdiff.mp h1).1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne,h⟩)
  rw [sum_mark]
  by_cases hl : Legal G (Y ∪ F)
  · rw [mark_false (not_not.mpr hl)]
    by_cases hw : Witness G A E (Y ∪ F)
    · rw [mark_true hw, mul_one, mul_zero, add_zero]
      exact le_add_of_nonneg_right (by positivity)
    · rw [mark_false hw, mul_zero, add_zero, zero_add]
      have hnot : ¬ F.card ≤ 2 * (good G A E (Y ∪ F)).card :=
        fun hle => hw ⟨hl, Finset.subset_union_right, hle⟩
      have hcard := Finset.card_filter_add_card_filter_not (s := F) P
      have hle := Finset.card_le_card hh
      have hnat : F.card ≤ 2 * (F.filter fun u => ¬P u).card := by omega
      exact_mod_cast hnat
  · rw [mark_true hl, mul_one]
    have hm := mark_nonneg (Witness G A E (Y ∪ F))
    exact (le_add_of_nonneg_left (mul_nonneg (by positivity) hm)).trans
      (le_add_of_nonneg_right (by positivity))

end Deterministic

theorem witness_probability (h : Terminal G μ p β) {A E : Finset V}
    (ha : A.Nonempty) (he : E ∈ G) (hs : A ⊆ E) (hF : (E \ A).Nonempty) :
    p^(E \ A).card / 2 ≤ avg μ (fun Y => mark (Witness G A E Y)) := by
  let F := E \ A
  obtain ⟨a,hA⟩ := ha
  have hproper : F ⊂ E := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro hsub
    exact (Finset.mem_sdiff.mp (hsub (hs hA))).2 hA
  have hf := deficit_small h he hF hproper
  have hdel : (∑ u ∈ F, deficit G μ (E.erase u)) ≤ (F.card : ℝ) / 8 := by
    calc
      _ ≤ ∑ _u ∈ F, (1/8 : ℝ) := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        obtain ⟨huE,hn⟩ := Finset.mem_sdiff.mp hu
        have hne : a ≠ u := fun heq => hn (heq ▸ hA)
        exact deficit_small h he ⟨a, Finset.mem_erase.mpr ⟨hne,hs hA⟩⟩
          (Finset.erase_ssubset huE)
      _ = _ := by simp; ring
  have havg := avg_mono h.nonneg (fun Y => deletion_count G A E Y)
  rw [avg_const h.total, avg_add, avg_add, avg_scale, avg_scale, avg_scale,
      avg_sum μ F (fun u Y => mark (¬ Legal G (Y ∪ E.erase u)))] at havg
  change (F.card : ℝ) ≤ (F.card : ℝ) * avg μ (fun Y => mark (Witness G A E (Y ∪ F))) +
    (F.card : ℝ) * deficit G μ F + 2 * (∑ u ∈ F, deficit G μ (E.erase u)) at havg
  have hpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hhalf : (1/2 : ℝ) ≤ avg μ (fun Y => mark (Witness G A E (Y ∪ F))) := by
    apply le_of_mul_le_mul_left _ hpos
    linarith [mul_le_mul_of_nonneg_left hf hpos.le]
  rw [insert_event h F (Witness G A E) (fun _ hw => ⟨hw.2.1, hw.1⟩), div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hhalf (pow_pos h.ppos _).le

def witnessCount (G : Graph V) (A : Finset V) (d : ℕ) (Y : Finset V) : ℝ :=
  ∑ E ∈ link G A d, mark (Witness G A E Y)

theorem first_moment (h : Terminal G μ p β) {A : Finset V} (ha : A.Nonempty)
    {d : ℕ} (hd : 0 < d) :
    load G p A d / 2 ≤ avg μ (witnessCount G A d) := by
  unfold witnessCount
  rw [avg_sum μ (link G A d) (fun E Y => mark (Witness G A E Y))]
  calc
    _ = ∑ _E ∈ link G A d, p^d / 2 := by simp [load]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro E he
      have hF : (E \ A).Nonempty := Finset.card_pos.mp (by rwa [diff_size he])
      obtain ⟨hG, hA, _⟩ := mem_link.mp he
      simpa only [diff_size he] using witness_probability h ha hG hA hF

def joint (G : Graph V) (μ : Finset V → ℝ) (A E E' : Finset V) : ℝ :=
  avg μ fun Y => mark (Witness G A E Y) * mark (Witness G A E' Y)

theorem joint_bound (h : Terminal G μ p β) {A E E' D : Finset V} {d : ℕ}
    (he : E ∈ link G A d) (he' : E' ∈ link G A d)
    (hi : (E \ A) ∩ (E' \ A) = D) :
    joint G μ A E E' ≤ p^d * p^(d - D.card) := by
  have hsize : ((E \ A) ∪ (E' \ A)).card = d + (d - D.card) := by
    have hc := Finset.card_union_add_card_inter (E \ A) (E' \ A)
    have hle : D.card ≤ (E \ A).card := by
      rw [← hi]
      exact Finset.card_le_card Finset.inter_subset_left
    rw [hi, diff_size he, diff_size he'] at hc
    rw [diff_size he] at hle
    omega
  have hb := contains_le h ((E \ A) ∪ (E' \ A))
  rw [hsize, pow_add] at hb
  refine (avg_mono h.nonneg ?_).trans hb
  intro Y
  by_cases h1 : Witness G A E Y
  · by_cases h2 : Witness G A E' Y
    · have hm := Finset.union_subset h1.2.1 h2.2.1
      rw [mark_true h1, mark_true h2, mark_true hm, mul_one]
    · rw [mark_false h2, mul_zero]; exact mark_nonneg _
  · rw [mark_false h1, zero_mul]; exact mark_nonneg _

theorem joint_zero (h : Terminal G μ p β) {A E E' D : Finset V} {d : ℕ}
    (he : E ∈ link G A d) (he' : E' ∈ link G A d)
    (hi : (E \ A) ∩ (E' \ A) = D) (ht : ¬ d ≤ 2 * D.card) :
    joint G μ A E E' ≤ 0 := by
  refine (avg_mono h.nonneg (g := fun _ => 0) ?_).trans (avg_const h.total 0).le
  intro Y
  by_cases h1 : Witness G A E Y
  · by_cases h2 : Witness G A E' Y
    · have hc := h1.half_overlap (mem_link.mp he').1 h2.2.1 (mem_link.mp he).2.1
      rw [diff_size he, hi] at hc
      exact (ht hc).elim
    · rw [mark_false h2, mul_zero]
  · rw [mark_false h1, zero_mul]

/-- Group the second edges first by the exact intersection. Only after extracting
the common power of p may we enlarge a group to a whole smaller link. -/
theorem row_bound (h : Terminal G μ p β) {A E : Finset V} {d : ℕ} (hd : 0 < d)
    (he : E ∈ link G A d)
    (ih : ∀ b < d, ∀ B : Finset V, B.Nonempty → load G p B b ≤ 64^b) :
    (∑ E' ∈ link G A d, joint G μ A E E') ≤
      p^d * ((2 : ℝ)^d * 64^(d/2)) := by
  let key (E' : Finset V) := (E \ A) ∩ (E' \ A)
  have maps : ∀ E' ∈ link G A d, key E' ∈ (E \ A).powerset :=
    fun _ _ => Finset.mem_powerset.mpr Finset.inter_subset_left
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _D ∈ (E \ A).powerset, p^d * 64^(d/2) := by
      refine Finset.sum_le_sum (fun D hD => ?_)
      have hD' := Finset.mem_powerset.mp hD
      have hsize := Finset.card_le_card hD'
      rw [diff_size he] at hsize
      by_cases ht : d ≤ 2 * D.card
      · have haD : Disjoint A D := Finset.disjoint_left.mpr
          (fun _ hA hmem => (Finset.mem_sdiff.mp (hD' hmem)).2 hA)
        have hsub : (link G A d).filter (fun E' => key E' = D) ⊆
            link G (A ∪ D) (d - D.card) := by
          intro E' hE'
          obtain ⟨he', hs⟩ := Finset.mem_filter.mp hE'
          obtain ⟨hg, ha, hc⟩ := mem_link.mp he'
          have hDE' : D ⊆ E' := by
            rw [← hs]
            exact Finset.inter_subset_right.trans Finset.sdiff_subset
          apply mem_link.mpr
          refine ⟨hg, Finset.union_subset ha hDE', ?_⟩
          rw [Finset.card_union_of_disjoint haD]
          omega
        have hne : (A ∪ D).Nonempty := by
          have : D.Nonempty := Finset.card_pos.mp (by omega)
          exact this.mono Finset.subset_union_right
        have hl := ih (d - D.card) (by omega) (A ∪ D) hne
        have hl' := hl.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64)
          (show d - D.card ≤ d/2 by omega))
        calc
          _ ≤ ∑ _E' ∈ (link G A d).filter (fun E' => key E' = D),
              p^d * p^(d - D.card) := by
            apply Finset.sum_le_sum
            intro E' hE'
            obtain ⟨he',hi⟩ := Finset.mem_filter.mp hE'
            exact joint_bound h he he' hi
          _ ≤ ∑ _E' ∈ link G (A ∪ D) (d-D.card), p^d * p^(d-D.card) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intros
            exact mul_nonneg (pow_pos h.ppos _).le (pow_pos h.ppos _).le
          _ = p^d * load G p (A ∪ D) (d-D.card) := by simp [load]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl' (pow_pos h.ppos _).le
      · have hnon : 0 ≤ p^d * 64^(d/2) := mul_nonneg (pow_pos h.ppos _).le (by positivity)
        apply le_trans _ hnon
        apply Finset.sum_nonpos
        intro E' hE'
        obtain ⟨he',hi⟩ := Finset.mem_filter.mp hE'
        exact joint_zero h he he' hi ht
    _ = _ := by simp [diff_size he]; ring

theorem second_moment (h : Terminal G μ p β) (A : Finset V) {d : ℕ} (hd : 0 < d)
    (ih : ∀ b < d, ∀ B : Finset V, B.Nonempty → load G p B b ≤ 64^b) :
    avg μ (fun Y => witnessCount G A d Y ^ 2) ≤
      load G p A d * ((2 : ℝ)^d * 64^(d/2)) := by
  have he : ∀ Y, witnessCount G A d Y ^ 2 =
      ∑ E ∈ link G A d, ∑ E' ∈ link G A d, mark (Witness G A E Y) * mark (Witness G A E' Y) :=
    fun Y => by
      simp only [witnessCount, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
  simp_rw [he]
  rw [avg_sum μ (link G A d) (fun E Y =>
    ∑ E' ∈ link G A d, mark (Witness G A E Y) * mark (Witness G A E' Y))]
  calc
    _ ≤ ∑ _E ∈ link G A d, p^d * ((2 : ℝ)^d * 64^(d/2)) := by
      apply Finset.sum_le_sum
      intro E he'
      rw [avg_sum μ (link G A d) (fun E' Y => mark (Witness G A E Y) * mark (Witness G A E' Y))]
      exact row_bound h hd he' ih
    _ = _ := by simp [load]; ring

theorem deficit_nonneg (h : Terminal G μ p β) (A : Finset V) :
    0 ≤ deficit G μ A :=
  Finset.sum_nonneg (fun Y _ => mul_nonneg (h.nonneg Y) (mark_nonneg _))

private theorem scale_aux {d : ℕ} (hd : 0 < d) :
    4 * ((2 : ℝ)^d * 64^(d/2)) ≤ 64^d := by
  have h4 : (4 : ℝ) ≤ 4^d := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show 1 ≤ d from hd)
  have h8 : (64 : ℝ)^(d/2) ≤ 8^d := by
    rw [show (64 : ℝ) = 8^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (4 : ℝ)^d * (2^d * 8^d) := by gcongr
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

/-- Squaring W - 2K on the event of failed insertion gives the required
second-moment inequality without introducing a conditional measure. -/
private theorem load_step (h : Terminal G μ p β) {A : Finset V} (ha : A.Nonempty)
    {d : ℕ} (hd : 0 < d)
    (ih : ∀ b < d, ∀ B : Finset V, B.Nonempty → load G p B b ≤ 64^b) :
    load G p A d ≤ 64^d * deficit G μ A := by
  let K := (2 : ℝ)^d * 64^(d/2)
  let W := witnessCount G A d
  have hk : 0 < K := by unfold K; positivity
  have hpw : ∀ Y, (4*K) * W Y ≤ W Y ^ 2 + (4*K^2) * mark (¬ Legal G (Y ∪ A)) := by
    intro Y
    by_cases hl : Legal G (Y ∪ A)
    · have hz : W Y = 0 := by
        apply Finset.sum_eq_zero
        intro E he
        exact mark_false (fun hw => hw.blocks (mem_link.mp he).1 hl)
      simp only [hz, mark_false (not_not.mpr hl)]
      norm_num
    · rw [mark_true hl]
      nlinarith [sq_nonneg (W Y - 2*K)]
  have hmean := avg_mono h.nonneg hpw
  rw [avg_scale, avg_add, avg_scale] at hmean
  change (4*K) * avg μ W ≤ avg μ (fun Y => W Y ^ 2) + (4*K^2) * deficit G μ A at hmean
  have h1 : load G p A d / 2 ≤ avg μ W := first_moment h ha hd
  have h2 : avg μ (fun Y => W Y ^ 2) ≤ load G p A d * K := second_moment h A hd ih
  have h3 : load G p A d ≤ 4*K * deficit G μ A := by
    apply le_of_mul_le_mul_left _ hk
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4*K by positivity)]
  exact h3.trans (mul_le_mul_of_nonneg_right (scale_aux hd) (deficit_nonneg h A))

/-- The diagonal at depth zero is a single edge, counted at most once. -/
theorem load_le (h : Terminal G μ p β) (d : ℕ) (A : Finset V) (ha : A.Nonempty) :
    load G p A d ≤ 64^d := by
  induction d using Nat.strong_induction_on generalizing A with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      have hsmall : (link G A 0).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        have huniq : ∀ E ∈ link G A 0, A = E := by
          intro E he
          obtain ⟨_,hs,hc⟩ := mem_link.mp he
          exact Finset.eq_of_subset_of_card_le hs (by omega)
        exact fun E he E' he' => (huniq E he).symm.trans (huniq E' he')
      simpa [load] using (show ((link G A 0).card : ℝ) ≤ 1 by exact_mod_cast hsmall)
    · exact (load_step h ha (Nat.pos_of_ne_zero hd) ih).trans
        (mul_le_of_le_one_right (by positivity) (deficit_le_one h A))

/-- The first inequality in equation (10) for every positive depth. -/
theorem load_le_deficit (h : Terminal G μ p β) {d : ℕ} (hd : 0 < d)
    {A : Finset V} (ha : A.Nonempty) :
    load G p A d ≤ 64^d * deficit G μ A :=
  load_step h ha hd (fun b _ B hb => load_le h b B hb)

/-- Local codegree conclusion (3), written with a positive denominator. -/
theorem local_bound {q : ℝ} (hq : 0 < q) (h : Terminal G μ (128*q) β)
    {d : ℕ} (hd : 0 < d) {A : Finset V} (ha : A.Nonempty) :
    ((link G A d).card : ℝ) ≤ β * A.card / (2*q)^d := by
  by_cases hl : (link G A d).Nonempty
  · obtain ⟨E,he⟩ := hl
    obtain ⟨he', hs, hc⟩ := mem_link.mp he
    have hp : A ⊂ E := Finset.ssubset_iff_subset_ne.mpr
      ⟨hs, fun heq => by subst E; omega⟩
    have hh := (load_le_deficit h hd ha).trans
      (mul_le_mul_of_nonneg_left (h.stop E he' A ha hp) (by positivity))
    unfold load at hh
    rw [show (128 : ℝ)*q = 64 * (2*q) by ring, mul_pow, mul_left_comm] at hh
    exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_left hh (by positivity))
  · have hb := h.beta
    rw [Finset.not_nonempty_iff_eq_empty.mp hl, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ## Decision trees

The tree records every yes/no query and the allowed removal of redundant edges.
Its constructor for a terminal node specifies only the hypergraph at that node.
The coverage and uniqueness of the routed cell are derived below.
-/

structure Plan (V : Type*) where
  container : Finset V → Finset V
  remainder : Finset V → Graph V

def units (S : Finset V) : Graph V := S.image fun u => {u}

def Cell (R : Plan V) (S I : Finset V) : Prop :=
  S ⊆ I ∧ I ⊆ R.container S ∧ Legal (R.remainder S) I

/-- The graph at a leaf is exactly the surviving edges with the singleton
exclusions reattached. An intermediate graph may be replaced by its minimal edges. -/
inductive Tree (R : Plan V) : Graph V → Finset V → Graph V → Prop where
  | leaf (S : Finset V) :
      Tree R (R.remainder S ∪ units (R.container S)ᶜ) S {S}
  | prune {B B' K : Graph V} {S : Finset V}
      (sub : B' ⊆ B) (cover : ∀ E ∈ B, ∃ F ∈ B', F ⊆ E)
      (child : Tree R B' S K) : Tree R B S K
  | ask {B K L : Graph V} {S : Finset V} (U : Finset V)
      (yes : Tree R (B.image fun E => E \ U) (S ∪ U) K)
      (no : Tree R (insert U B) S L) : Tree R B S (K ∪ L)

section TreeAux
omit [Fintype V]

theorem legal_union (B B' : Graph V) (I : Finset V) :
    Legal (B ∪ B') I ↔ Legal B I ∧ Legal B' I := by
  simp [Legal, or_imp, forall_and]

theorem legal_insert (B : Graph V) (U I : Finset V) :
    Legal (insert U B) I ↔ (¬ U ⊆ I) ∧ Legal B I := by
  simp [Legal]

theorem legal_units (S I : Finset V) : Legal (units S) I ↔ ∀ u ∈ S, u ∉ I := by
  simp [Legal, units]

theorem legal_erase (B : Graph V) {U I : Finset V} (h : U ⊆ I) :
    Legal (B.image fun E => E \ U) I ↔ Legal B I := by
  constructor
  · intro hl E he hsub
    exact hl _ (Finset.mem_image_of_mem (fun E => E \ U) he) (Finset.sdiff_subset.trans hsub)
  · intro hl F hf hs
    obtain ⟨E,he,rfl⟩ := Finset.mem_image.mp hf
    apply hl E he
    intro u hu
    by_cases hm : u ∈ U
    · exact h hm
    · exact hs (Finset.mem_sdiff.mpr ⟨hu,hm⟩)

end TreeAux

theorem legal_outside (C I : Finset V) :
    Legal (units Cᶜ) I ↔ I ⊆ C := by
  rw [legal_units]
  constructor
  · intro h u hu
    by_contra hn
    exact h u (Finset.mem_compl.mpr hn) hu
  · exact fun h u hu hm => Finset.mem_compl.mp hu (h hm)

/-- The decision tree partitions the indicated conditional family. The proof
works for every input simultaneously and needs no independence assumptions. -/
theorem Tree.partition {R : Plan V} {B K : Graph V} {S : Finset V}
    (tree : Tree R B S K) (I : Finset V) :
    ((S ⊆ I ∧ Legal B I) ↔ ∃ T ∈ K, Cell R T I) ∧
      ∀ T ∈ K, ∀ T' ∈ K, Cell R T I → Cell R T' I → T = T' := by
  induction tree with
  | leaf S =>
    simp [Cell, legal_union, legal_outside, and_comm]
  | @prune B B' K S sub cover _ ih =>
    have he : Legal B I ↔ Legal B' I := by
      constructor
      · exact fun h E he => h E (sub he)
      · intro h E he hs
        obtain ⟨F,hF,hFE⟩ := cover E he
        exact h F hF (hFE.trans hs)
    rwa [he]
  | @ask B K L S U _ _ ihY ihN =>
    have hy : ∀ T ∈ K, Cell R T I → S ⊆ I ∧ U ⊆ I ∧ Legal B I := by
      intro T ht hc
      obtain ⟨hs,hb⟩ := ihY.1.mpr ⟨T,ht,hc⟩
      obtain ⟨hs',hu⟩ := Finset.union_subset_iff.mp hs
      exact ⟨hs',hu,(legal_erase B hu).mp hb⟩
    have hn : ∀ T ∈ L, Cell R T I → S ⊆ I ∧ (¬ U ⊆ I) ∧ Legal B I := by
      intro T ht hc
      obtain ⟨hs,hb⟩ := ihN.1.mpr ⟨T,ht,hc⟩
      exact ⟨hs,(legal_insert B U I).mp hb⟩
    constructor
    · constructor
      · rintro ⟨hs,hb⟩
        by_cases hU : U ⊆ I
        · obtain ⟨T,ht,hc⟩ := ihY.1.mp
            ⟨Finset.union_subset hs hU, (legal_erase B hU).mpr hb⟩
          exact ⟨T,Finset.mem_union_left _ ht,hc⟩
        · obtain ⟨T,ht,hc⟩ := ihN.1.mp ⟨hs,(legal_insert B U I).mpr ⟨hU,hb⟩⟩
          exact ⟨T,Finset.mem_union_right _ ht,hc⟩
      · rintro ⟨T, ht, hc⟩
        rcases Finset.mem_union.mp ht with h | h
        · exact ⟨(hy T h hc).1,(hy T h hc).2.2⟩
        · exact ⟨(hn T h hc).1,(hn T h hc).2.2⟩
    · intro T ht T' ht' hc hc'
      rcases Finset.mem_union.mp ht with h | h <;>
        rcases Finset.mem_union.mp ht' with h' | h'
      · exact ihY.2 T h T' h' hc hc'
      · exact ((hn T' h' hc').2.1 (hy T h hc).2.1).elim
      · exact ((hn T h hc).2.1 (hy T' h' hc').2.1).elim
      · exact ihN.2 T h T' h' hc hc'

/-- The construction in Section 3 is an explicit input. Its fields refer to
a tree, lengths, single-site balance, and proper-face insertion estimates.
There is no local link bound or signed partition among these fields. -/
structure Prepared (H : Graph V) (r : ℕ) (q β : ℝ) where
  plan : Plan V
  keys : Graph V
  tree : Tree plan H ∅ keys
  size : ∀ S ∈ keys, (S.card : ℝ) ≤ 256*q*Fintype.card V/β
  width : ∀ S ∈ keys, ∀ E ∈ plan.remainder S, E.card ≤ r
  law : ∀ S ∈ keys, ∃ μ, Terminal (plan.remainder S) μ (128*q) β

/-- Conditional input corresponding to the decision tree at the stopping
condition (9). It is passed to the final theorem, never asserted as an axiom. -/
def DecisionTreeInput (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (H : Graph V) (r : ℕ) (q β : ℝ), 2 ≤ r → 0 < q → q < 1 / 256 →
    0 < β → β ≤ 1 / (8 * r) → (∀ E ∈ H, E.Nonempty ∧ E.card ≤ r) →
    Nonempty (Prepared H r q β)

/-! ## Signed clauses on the original variables -/

abbrev Lit (X : Type*) := X × Bool

def negLit {X : Type*} (l : Lit X) : Lit X := (l.1, !l.2)

def falseLits {X : Type*} [Fintype X] (x : X → Bool) : Finset (Lit X) :=
  Finset.univ.filter (fun l => x l.1 ≠ l.2)

/-- The standard semantics of a signed formula. A clause needs one true literal. -/
def Satisfies {X : Type*} (H : Graph (Lit X)) (x : X → Bool) : Prop :=
  ∀ E ∈ H, ∃ l ∈ E, x l.1 = l.2

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem satisfies_iff_legal (H : Graph (Lit X)) (x : X → Bool) :
    Satisfies H x ↔ Legal H (falseLits x) := by
  constructor
  · intro hs E he hsub
    obtain ⟨l,hl,ht⟩ := hs E he
    exact (Finset.mem_filter.mp (hsub hl)).2 ht
  · intro hl E he
    by_contra hn
    apply hl E he
    intro l hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ht => hn ⟨l,hm,ht⟩⟩

omit [DecidableEq X] in
theorem flipped_mem (x : X → Bool) (l : Lit X) :
    negLit l ∉ falseLits x ↔ l ∈ falseLits x := by
  simp [falseLits, negLit]


/-- Units fix the two boundary conditions of the cell. -/
def piece (R : Plan (Lit X)) (S : Finset (Lit X)) : Graph (Lit X) :=
  R.remainder S ∪ units (S.image negLit) ∪ units (R.container S)ᶜ

theorem piece_iff_cell (R : Plan (Lit X)) (S : Finset (Lit X)) (x : X → Bool) :
    Satisfies (piece R S) x ↔ Cell R S (falseLits x) := by
  have hh : Legal (units (S.image negLit)) (falseLits x) ↔ S ⊆ falseLits x := by
    rw [legal_units]
    constructor
    · exact fun h l hl => (flipped_mem x l).mp
        (h _ (Finset.mem_image_of_mem negLit hl))
    · intro h _ ht
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp ht
      exact (flipped_mem x l).mpr (h hl)
  rw [satisfies_iff_legal, piece, legal_union, legal_union, hh, legal_outside, Cell]
  tauto

theorem signed_partition {H : Graph (Lit X)} {K : Graph (Lit X)} {R : Plan (Lit X)}
    (ht : Tree R H ∅ K) (x : X → Bool) :
    (Satisfies H x ↔ ∃ S ∈ K, Satisfies (piece R S) x) ∧
      ∀ S ∈ K, ∀ T ∈ K, Satisfies (piece R S) x → Satisfies (piece R T) x → S = T := by
  have hh := ht.partition (falseLits x)
  simp only [satisfies_iff_legal H, piece_iff_cell, Finset.empty_subset, true_and] at *
  exact hh

omit [Fintype V] in
theorem units_size {A E : Finset V} (he : E ∈ units A) : E.card = 1 := by
  obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp he
  exact Finset.card_singleton _

theorem piece_width {R : Plan (Lit X)} {S : Finset (Lit X)} {r : ℕ}
    (hr : 1 ≤ r) (hw : ∀ E ∈ R.remainder S, E.card ≤ r) :
    ∀ E ∈ piece R S, E.card ≤ r := by
  intro E he
  rcases Finset.mem_union.mp he with h | h
  · rcases Finset.mem_union.mp h with h' | h'
    · exact hw E h'
    · exact (units_size h').le.trans hr
  · exact (units_size h).le.trans hr

theorem piece_local_bound {R : Plan (Lit X)} {S A : Finset (Lit X)}
    {q β : ℝ} {μ : Finset (Lit X) → ℝ} (hq : 0 < q)
    (h : Terminal (R.remainder S) μ (128*q) β) {d : ℕ} (hd : 0 < d)
    (ha : A.Nonempty) :
    ((link (piece R S) A d).card : ℝ) ≤ β * A.card / (2*q)^d := by
  refine le_trans ?_ (local_bound hq h hd ha)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro E he
  obtain ⟨hm, hs, hc⟩ := mem_link.mp he
  refine mem_link.mpr ⟨?_, hs, hc⟩
  have hne : E.card ≠ 1 := by have := Finset.card_pos.mpr ha; omega
  rcases Finset.mem_union.mp hm with h1 | h1
  · rcases Finset.mem_union.mp h1 with h2 | h2
    · exact h2
    · exact (hne (units_size h2)).elim
  · exact (hne (units_size h1)).elim

/-! ## Counting the fingerprints without a polynomial prefactor -/

omit [DecidableEq V] in
theorem count_keys (K : Graph V) (u : ℝ) (hu : 0 < u) (h1 : u ≤ 1)
    (hs : ∀ S ∈ K, (S.card : ℝ) ≤ Fintype.card V * u) :
    (K.card : ℝ) ≤ Real.exp (Fintype.card V * u * (1 - Real.log u)) := by
  have ht : (K.card : ℝ) * (u ^ ((Fintype.card V : ℝ) * u)) ≤
      Real.exp (Fintype.card V * u) := by
    calc
      _ = ∑ _S ∈ K, u ^ ((Fintype.card V : ℝ) * u) := by simp
      _ ≤ ∑ S ∈ K, u ^ S.card := by
        apply Finset.sum_le_sum
        intro S hS
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hu h1 (hs S hS)
      _ ≤ ∑ S ∈ (Finset.univ : Finset V).powerset, u ^ S.card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact fun S _ => Finset.mem_powerset.mpr (Finset.subset_univ S)
        · exact fun _ _ _ => (pow_pos hu _).le
      _ = (1+u)^(Fintype.card V) := by
        simpa using (Finset.prod_one_add (f := fun _ : V => u) Finset.univ).symm
      _ ≤ _ := by
        rw [Real.exp_nat_mul]
        apply pow_le_pow_left₀ (by positivity)
        simpa [add_comm] using Real.add_one_le_exp u
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hu ((Fintype.card V : ℝ) * u))
  refine ht.trans (le_of_eq ?_)
  rw [Real.rpow_def_of_pos hu, ← Real.exp_add]
  congr 1
  ring

def sparsity (ε : ℝ) := ε / (64 * Real.log (2 / ε))

private theorem log_base {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) :
    Real.log 2 ≤ Real.log (2 / ε) :=
  Real.log_le_log (by norm_num) ((le_div_iff₀ he).mpr (by linarith))

theorem sparsity_range {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) :
    0 < sparsity ε ∧ sparsity ε ≤ 1 := by
  have hlow := log_base he h1
  have hpos : 0 < Real.log (2 / ε) := by linarith [Real.log_two_gt_d9]
  unfold sparsity
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith [Real.log_two_gt_d9]

theorem sparsity_log {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) :
    1 - Real.log (sparsity ε) ≤ 9 * Real.log (2 / ε) := by
  have hlow := log_base he h1
  have hpos : 0 < Real.log (2 / ε) := by linarith [Real.log_two_gt_d9]
  have hl : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have heq := Real.log_div (by norm_num : (2 : ℝ) ≠ 0) he.ne'
  unfold sparsity
  rw [Real.log_div he.ne' (by positivity), Real.log_mul (by norm_num) hpos.ne']
  linarith [Real.log_le_sub_one_of_pos hpos, Real.log_two_gt_d9]

omit [DecidableEq X] in
theorem count_signed_keys {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1)
    (K : Graph (Lit X))
    (hs : ∀ S ∈ K, (S.card : ℝ) ≤ Fintype.card (Lit X) * sparsity ε) :
    (K.card : ℝ) ≤ (2 : ℝ) ^ (ε * Fintype.card X) := by
  obtain ⟨hu,hu'⟩ := sparsity_range he h1
  have hpos : 0 < Real.log (2 / ε) := by linarith [log_base he h1, Real.log_two_gt_d9]
  refine (count_keys K _ hu hu' hs).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (Fintype.card (Lit X) : ℝ) * sparsity ε * (9 * Real.log (2 / ε)) :=
      mul_le_mul_of_nonneg_left (sparsity_log he h1) (by positivity)
    _ = (18/64 : ℝ) * (ε * Fintype.card X) := by
      simp only [Lit, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
        sparsity]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_gt_d9]) (by positivity)

/-- Existence of a family of signed clauses with disjoint satisfaction sets.
The index set is itself a family of fingerprints. -/
def SignedBound (H : Graph (Lit X)) (r : ℕ) (ε : ℝ) : Prop :=
  ∃ (K : Graph (Lit X)) (out : Finset (Lit X) → Graph (Lit X)),
    (K.card : ℝ) ≤ (2 : ℝ) ^ (ε * Fintype.card X) ∧
    (∀ x : X → Bool, (Satisfies H x ↔ ∃ S ∈ K, Satisfies (out S) x) ∧
      ∀ S ∈ K, ∀ T ∈ K, Satisfies (out S) x → Satisfies (out T) x → S = T) ∧
    ∀ S ∈ K, (∀ E ∈ out S, E.card ≤ r) ∧
      ∀ (A : Finset (Lit X)) (d : ℕ), A.Nonempty → 0 < d →
        ((link (out S) A d).card : ℝ) ≤
          (A.card : ℝ) / (8 * r) * (65536 * r * Real.log (2 / ε) / ε)^d

/-- Section 6, conditional on the Section 3 decision tree. In particular the
outputs use exactly the original literal alphabet and no auxiliary coordinates. -/
theorem signed_sparsification (input : DecisionTreeInput (Lit X))
    (H : Graph (Lit X)) {r : ℕ} (hr : 2 ≤ r) (hw : ∀ E ∈ H, E.card ≤ r)
    {ε : ℝ} (he : 0 < ε) (h1 : ε ≤ 1) : SignedBound H r ε := by
  by_cases hem : ∅ ∈ H
  · refine ⟨∅, fun _ => ∅, ?_, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · intro x
      have hn : ¬Satisfies H x := by
        intro hs
        obtain ⟨_,hl,_⟩ := hs ∅ hem
        exact Finset.notMem_empty _ hl
      simp [hn]
    · simp
  have hgood : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ r :=
    fun E hE => ⟨Finset.nonempty_iff_ne_empty.mpr (fun hz => hem (hz ▸ hE)), hw E hE⟩
  let q := sparsity ε / (2048 * (r : ℝ))
  let β := 1 / (8 * (r : ℝ))
  have hrp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrr : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hu,hu'⟩ := sparsity_range he h1
  have hq : 0 < q := by unfold q; positivity
  have hb : 0 < β := by unfold β; positivity
  have hql : q < 1/256 := by
    unfold q
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨plan⟩ := input H r q β hr hq hql hb le_rfl hgood
  refine ⟨plan.keys, piece plan.plan, ?_, signed_partition plan.tree, ?_⟩
  · apply count_signed_keys he h1
    intro S hs
    refine (plan.size S hs).trans (le_of_eq ?_)
    unfold q β
    field_simp
    ring
  · intro S hs
    refine ⟨piece_width (by omega) (plan.width S hs), ?_⟩
    intro A d ha hd
    obtain ⟨μ, hm⟩ := plan.law S hs
    refine (piece_local_bound hq hm hd ha).trans (le_of_eq ?_)
    have hpos : 0 < Real.log (2 / ε) := by linarith [log_base he h1, Real.log_two_gt_d9]
    have hinv : (2*q)⁻¹ = 65536 * r * Real.log (2 / ε) / ε := by
      unfold q sparsity
      field_simp
      norm_num
    rw [div_eq_mul_inv, ← inv_pow, hinv]
    unfold β
    ring

end Flagship.Containers
