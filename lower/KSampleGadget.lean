import SampleRoom

/-! Simultaneous empirical thinning over all bounded signed support descriptions.
The cardinality argument uses independent uniform draws, including the duplicate
event. The complement of the sampled k-sets supplies a positive input. -/
namespace ExactWidth.Sample
open Finset Phase9.LocalBarrier
open Phase9.SampleBridge (small)
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
def missing (k : ℕ) (R : Finset (Finset V)) := (level (V:=V) k) \ R.biUnion (fun Z => Z.powersetCard k)
theorem missing_spec (k : ℕ) (R : Finset (Finset V)) :
    (∀ e∈missing k R,e.card=k) ∧ (∀ Z∈R,∀ e∈missing k R,¬e⊆Z) := by
  have w (e) (he : e∈missing k R) : e.card=k := (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  refine ⟨w,?_⟩
  intro Z hz e he sub
  exact (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨Z,hz,mem_powersetCard.mpr ⟨sub,w e he⟩⟩)
theorem missing_size (k : ℕ) (R : Finset (Finset V)) (s : ℕ) (width : R ⊆ level s) :
    (Fintype.card V).choose k ≤ (missing k R).card + R.card*s.choose k := by
  classical
  let used := R.biUnion (fun Z => Z.powersetCard k)
  have cost : used.card ≤ R.card*s.choose k := by
    calc
      _ ≤ ∑ Z∈R,(Z.powersetCard k).card := card_biUnion_le
      _ = ∑ _Z∈R,s.choose k := by
        apply sum_congr rfl; intro Z hz; rw [card_powersetCard,(mem_powersetCard.mp (width hz)).2]
      _ = _ := by simp
  have sub : level (V:=V) k ⊆ missing k R ∪ used := by
    intro e he; by_cases hu : e∈used
    · exact mem_union_right _ hu
    · exact mem_union_left _ (mem_sdiff.mpr ⟨he,hu⟩)
  simpa [level] using (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left cost _))

abbrev Code (k : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :=
  ↥(small (V:=V) (k-1)) → Option ↥(small (V:=V) k)
theorem code_count (k : ℕ) : Fintype.card (Code k V) =
    ((small (V:=V) k).card+1)^(small (V:=V) (k-1)).card := by simp [Code]

def passes {k : ℕ} (c : Code k V) (Z : Finset V) := ∀ i : ↥(small (V:=V) (k-1)),∀ y,c i=some y →
  i.val⊆Z → ∃ u∈y.val,u∈Z
theorem encode (k : ℕ) (K : Finset (Finset V)) (N : Finset V → Finset V)
    (sk : ∀ P∈K,P.card≤k-1 ∧ (N P).card≤k) :
    ∃ c : Code k V,∀ Z, passes c Z ↔ survives K N Z := by
  classical
  let c : Code k V := fun i => if m : i.val∈K then some ⟨N i.val,mem_filter.mpr ⟨mem_univ _,(sk _ m).2⟩⟩ else none
  refine ⟨c,?_⟩
  intro Z
  constructor
  · intro h P hp sub
    let i : ↥(small (V:=V) (k-1)) := ⟨P,mem_filter.mpr ⟨mem_univ _,(sk _ hp).1⟩⟩
    let y : ↥(small (V:=V) k) := ⟨N P,mem_filter.mpr ⟨mem_univ _,(sk _ hp).2⟩⟩
    exact h i y (by simp [c,i,y,hp]) sub
  · intro h i y eq sub
    by_cases hi : i.val∈K
    · have e : N i.val=y.val := by
        have rr : (some (⟨N i.val,mem_filter.mpr ⟨mem_univ _,(sk _ hi).2⟩⟩ : ↥(small (V:=V) k)))=some y := by simpa [c,hi] using eq
        exact congrArg Subtype.val (Option.some.inj rr)
      rw [←e]; exact h i.val hi sub
    · simp [c,hi] at eq

/-- Tests with more than m0 successes in the full level are not required to
be rare in the sample. The remaining descriptions are all controlled at once. -/
theorem gadget (k s M q m0 : ℕ)
    (room : (Fintype.card (Code k V)) * (M.choose q*m0^q*((Fintype.card V).choose s)^(M-q))+
     (Fintype.card V).choose s*(M.choose 2*((Fintype.card V).choose s)^(M-2)) <
     ((Fintype.card V).choose s)^M) :
    ∃ R : Finset (Finset V), R⊆level s ∧ R.card=M ∧
      (Fintype.card V).choose k ≤ (missing k R).card+M*s.choose k ∧
      (∀ Z∈R,∀ e∈missing k R,¬e⊆Z) ∧
      ∀ (K : Finset (Finset V)) (N : Finset V → Finset V),
        (∀ P∈K,P.card≤k-1 ∧ (N P).card≤k) →
        ((level s).filter (survives K N)).card≤m0 →
        (R.filter (survives K N)).card<q := by
  classical
  let Y := level (V:=V) s
  let YT := ↥Y
  let D (c : Code k V) : Finset YT := univ.filter (fun u : YT => passes c u.val)
  let T (c : Code k V) : Finset YT := if (D c).card≤m0 then D c else ∅
  have nn : Fintype.card YT=(Fintype.card V).choose s := by simp [YT,Y,level]
  have cost (c : Code k V) : (T c).card≤m0 := by dsimp only [T]; split <;> simp_all
  have exactTest (c : Code k V) : (D c).card=(Y.filter (passes c)).card := by
    have eq : (D c).image Subtype.val = Y.filter (passes c) := by
      ext Z; constructor
      · intro h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; exact mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩
      · intro h; obtain ⟨hz,good⟩ := mem_filter.mp h
        exact mem_image.mpr ⟨⟨Z,hz⟩,mem_filter.mpr ⟨mem_univ _,good⟩,rfl⟩
    rw [←eq,card_image_of_injective _ Subtype.val_injective]
  have total : ∑ c : Code k V,M.choose q*(T c).card^q*(Fintype.card YT)^(M-q) ≤
     Fintype.card (Code k V)*(M.choose q*m0^q*((Fintype.card V).choose s)^(M-q)) := by
    rw [nn]
    exact (sum_le_sum (s:=univ) (fun c _ => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cost c) q)))).trans_eq (by simp)
  obtain ⟨f,inj,low⟩ := Phase9.SampleTail.distinct_sample M q T (by
    rw [nn] at total ⊢
    exact (Nat.add_le_add_right total _).trans_lt room)
  let g (i : Fin M) := (f i).val
  have gi : Function.Injective g := fun _ _ eq => inj (Subtype.ext eq)
  let R := univ.image g
  have sub : R⊆Y := by intro Z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; exact (f i).property
  have card : R.card=M := by simp [R,card_image_of_injective _ gi]
  refine ⟨R,sub,card,by simpa [card] using missing_size k R s sub,(missing_spec k R).2,?_⟩
  intro K N widths rare
  obtain ⟨c,dc⟩ := encode k K N widths
  have dsize : (D c).card≤m0 := by rw [exactTest]; simpa [Y,dc] using rare
  have eq : (Phase9.SampleTail.hits (T c) f).image g = R.filter (survives K N) := by
    ext z
    constructor
    · intro h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have ht := (mem_filter.mp hi).2
      have ok : passes c (g i) := by simpa [T,D,dsize,g] using ht
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),(dc _).mp ok⟩
    · intro h; obtain ⟨hz,good⟩ := mem_filter.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      have ok := (dc _).mpr good
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa [T,D,dsize,g] using ok⟩,rfl⟩
  rw [←eq,card_image_of_injective _ gi]
  exact low c
end ExactWidth.Sample
