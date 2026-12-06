import KPrefixPiece
import Mathlib.Data.Nat.Choose.Bounds

/-! The same good signed tests as the published prefix argument.  The two inputs
to this bridge are a *positive* miss count and counts of individual cylinders;
neither is a signed-test assumption. -/
namespace ExplicitCNF.Signed
open Finset Phase9.LocalBarrier
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cyl (U : Finset (Finset V)) (P : Finset V) :=
  U.filter (P ⊆ ·)

omit [DecidableEq V] in
private theorem keys_total (K : Finset (Finset V)) (k p s : ℕ)
    (hV : Fintype.card V = s*p) (hs : 2≤s) (hk : 0<k)
    (wid : ∀ P∈K,P.card<k) :
    (∑ P∈K,p^(k-(P.card+1))) ≤ 2*s^(k-1)*p^(k-1) := by
  classical
  let f := fun j : ℕ => p^(k-(j+1))
  have split : (∑ P∈K, f P.card) = ∑ j∈range k, (K.filter (fun P => P.card=j)).card*f j := by
    rw [←sum_fiberwise_of_maps_to (g:=Finset.card) (t:=range k)
      (fun P hP=>mem_range.mpr (wid P hP)) (fun P=>f P.card)]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ _P∈K.filter (fun P=>P.card=j), f j := sum_congr rfl fun _ h=>congrArg f (mem_filter.mp h).2
      _ = _ := by simp
  have geom (r : ℕ) : ∑ j∈range (r+1), s^j ≤ 2*s^r-1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, pow_succ s r]
      have pos : 0 < s^r := by positivity
      have big := Nat.mul_le_mul_left (s^r) hs
      omega
  change (∑ P∈K, f P.card) ≤ _
  rw [split]
  calc
    _ ≤ ∑ j∈range k, s^j*p^(k-1) := by
      apply sum_le_sum
      intro j hj
      have lt := mem_range.mp hj
      have sub : K.filter (fun P=>P.card=j) ⊆ (univ : Finset V).powersetCard j :=
        fun P h => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp h).2⟩
      have cnt : (K.filter (fun P=>P.card=j)).card ≤ (s*p)^j := by
        refine (card_le_card sub).trans ?_
        simpa [hV] using (Nat.choose_le_pow (s*p) j)
      apply (Nat.mul_le_mul_right (f j) cnt).trans_eq
      dsimp [f]
      rw [mul_pow, mul_assoc, ←pow_add]
      congr 2; omega
    _ = (∑ j∈range k,s^j)*p^(k-1) := by rw [sum_mul]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      have eq : k-1+1=k := by omega
      have g := geom (k-1)
      rw [eq] at g
      omega

/-- Union over the negative rescue variables for the actual signed test. -/
theorem rescued_count {U : Finset (Finset V)} {k p s : ℕ}
    (hV : Fintype.card V = s*p) (hs : 2≤s) (hk : 0<k)
    (cylBound : ∀ E : Finset V, E.card≤k → (cyl U E).card ≤ p^(k-E.card))
    (K : Finset (Finset V)) (N : Finset V → Finset V)
    (bounds : ∀ P∈K,P.card≤k-1 ∧ (N P).card≤k ∧ Disjoint P (N P)) :
    (U.filter (survives K N)).card ≤ (U.filter (avoids K)).card+2*k*s^(k-1)*p^(k-1) := by
  classical
  let X (P : Finset V) := (N P).biUnion (fun v => cyl U (insert v P))
  have sub : U.filter (survives K N) ⊆ U.filter (avoids K) ∪ K.biUnion X := by
    intro Z hZ
    obtain ⟨hl,good⟩ := mem_filter.mp hZ
    by_cases av : avoids K Z
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,av⟩)
    · obtain ⟨P,hp,bad⟩ : ∃ P∈K,P⊆Z := by simpa [avoids] using av
      obtain ⟨u,un,uz⟩ := good P hp bad
      exact mem_union_right _ (mem_biUnion.mpr ⟨P,hp,mem_biUnion.mpr
        ⟨u,un,mem_filter.mpr ⟨hl,insert_subset uz bad⟩⟩⟩)
  have one (P) (hp : P∈K) : (X P).card ≤ k*p^(k-(P.card+1)) := by
    obtain ⟨pw,nw,ds⟩ := bounds P hp
    calc
      _ ≤ ∑ v∈N P,(cyl U (insert v P)).card := card_biUnion_le
      _ ≤ ∑ _v∈N P, p^(k-(P.card+1)) := by
        apply sum_le_sum
        intro v hv
        have sz : (insert v P).card=P.card+1 := card_insert_of_notMem (fun z=>disjoint_left.mp ds z hv)
        simpa [sz] using cylBound (insert v P) (by rw [sz]; omega)
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (p^(k-(P.card+1))) nw
  have key := keys_total K k p s hV hs hk (fun P hp=> by have := (bounds P hp).1; omega)
  have aux : (K.biUnion X).card ≤ 2*k*s^(k-1)*p^(k-1) := calc
    _ ≤ ∑ P∈K,(X P).card := card_biUnion_le
    _ ≤ ∑ P∈K,k*p^(k-(P.card+1)) := sum_le_sum one
    _ = k*(∑ P∈K,p^(k-(P.card+1))) := by rw [mul_sum]
    _ ≤ _ := (Nat.mul_le_mul_left k key).trans_eq (by ring)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left aux _))

/-- Positive miss estimates on the full polynomial alphabet imply the original
Sample predicate on *every* retained alphabet of mass at least one third. -/
theorem sample_of_counts {R U : Finset (Finset V)} {k p s : ℕ} {a : ℝ}
    (hV : Fintype.card V = s*p) (hs : 2≤s) (hk : 0<k) (powle : s^k≤p)
    (sub : R⊆U) (total : U.card=p^k) (kept : U.card≤3*R.card) (a0 : 0≤a)
    (cylBound : ∀ E : Finset V, E.card≤k → (cyl U E).card ≤ p^(k-E.card))
    (miss : ∀ K : Finset (Finset V), (∀ P∈K, P.card ≤ k-1) →
      (level (V:=V) k).card ≤ 24*((level k).filter (fun e => ¬avoids K e)).card →
      ((U.filter (avoids K)).card:ℝ)*s ≤ a*U.card) :
    ExactWidth.Prefix.Sample k R (3*(a+2*k)/s) := by
  classical
  intro K N bounds good
  have risk := rescued_count hV hs hk cylBound K N bounds
  have m := miss K (fun P h=> (bounds P h).1) good
  have sr := card_le_card (filter_subset_filter (survives K N) sub)
  have risk' : ((R.filter (survives K N)).card:ℝ) ≤ (U.filter (avoids K)).card+(2*k*s^(k-1)*p^(k-1):ℕ) := by exact_mod_cast sr.trans risk
  have sk : s^(k-1)*s = s^k := by rw [←pow_succ]; congr 1; omega
  have pk : p*p^(k-1) = p^k := by rw [←pow_succ']; congr 1; omega
  have ar : 2*k*s^(k-1)*p^(k-1)*s ≤ 2*k*U.card := calc
    _ = 2*k*(s^(k-1)*s)*p^(k-1) := by ring
    _ ≤ 2*k*p*p^(k-1) := by rw [sk]; gcongr
    _ = _ := by rw [mul_assoc,pk,total]
  have cast : ((2*k*s^(k-1)*p^(k-1) : ℕ):ℝ)*s ≤ 2*(k:ℝ)*U.card := by exact_mod_cast ar
  have keep' : (U.card:ℝ)≤3*R.card := by exact_mod_cast kept
  have sn : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  rw [div_mul_eq_mul_div,le_div_iff₀ sn]
  nlinarith only [mul_le_mul_of_nonneg_right risk' (le_of_lt sn),m,cast,
    mul_le_mul_of_nonneg_left keep' (show 0≤a+2*(k:ℝ) by positivity)]
#print axioms sample_of_counts
end ExplicitCNF.Signed
