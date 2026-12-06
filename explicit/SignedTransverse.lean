import SignedLift
/-! Lifting an upper-shadow density to the transverse (k-1)-sets.
Ordered colliding pairs suffice, costing at most r(r-1)/s of the layer. -/
namespace ExplicitCNF.Signed
open Finset Phase9.LocalBarrier
open scoped Classical
variable {X F : Type*} [Fintype X] [Fintype F] [DecidableEq X] [DecidableEq F]

def collision (e : Finset (X×F)) : Prop := ∃ z∈e, ∃ y∈e, z.1=y.1 ∧ z≠y

private theorem choose_pair (h r : ℕ) (hh : 2≤h) (hr : 2≤r) :
    h*(h-1)*(h-2).choose (r-2) = h.choose r*r*(r-1) := by
  obtain ⟨h',rfl⟩ : ∃ h', h=h'+2 := ⟨h-2,by omega⟩
  obtain ⟨r',rfl⟩ : ∃ r', r=r'+2 := ⟨r-2,by omega⟩
  rw [show h'+2-1=h'+1 by omega, show r'+2-1=r'+1 by omega, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have h1 := Nat.add_one_mul_choose_eq h' r'
  have h2 := Nat.add_one_mul_choose_eq (h'+1) (r'+1)
  nlinarith only [congrArg (fun n => (h'+1+1)*n) h1,
    congrArg (fun n => n*(r'+1)) h2]

theorem collision_count (r : ℕ) (hs : 2≤Fintype.card X) (hp : 1≤Fintype.card F) :
    ((level (V:=X×F) r).filter collision).card * Fintype.card X
       ≤ r^2 * (level (V:=X×F) r).card := by
  classical
  let s := Fintype.card X
  let p := Fintype.card F
  let h := Fintype.card (X×F)
  have heq : h=s*p := Fintype.card_prod X F
  change 2≤s at hs
  change 1≤p at hp
  have hh : 2≤h := by rw [heq];nlinarith
  by_cases hr : 2≤r
  · let family (z : X×F) := ((univ : Finset F).erase z.2).biUnion (fun b => flower r {z} (z.1,b))
    have sub : (level (V:=X×F) r).filter collision ⊆ univ.biUnion family := by
      intro e hem
      obtain ⟨lev,⟨⟨x,y⟩,xy,⟨x',y'⟩,xy',eq,diff⟩⟩ := mem_filter.mp hem
      change x=x' at eq
      subst x'
      have neq : y'≠y := by rintro rfl; exact diff rfl
      apply mem_biUnion.mpr
      refine ⟨(x,y),mem_univ _,mem_biUnion.mpr ⟨y',mem_erase.mpr ⟨neq,mem_univ _⟩,?_⟩⟩
      exact mem_filter.mpr ⟨lev,insert_subset xy' (singleton_subset_iff.mpr xy)⟩
    let Q := (h-2).choose (r-2)
    have fc (z : X×F) : (family z).card ≤ (p-1)*Q := by
      change ((univ.erase z.2).biUnion (fun b => flower r {z} (z.1,b))).card ≤ (p-1)*Q
      apply card_biUnion_le.trans
      calc
        _ = ∑ _b∈((univ : Finset F).erase z.2),Q := by
          apply sum_congr rfl
          intro b hb
          have neq := (mem_erase.mp hb).1
          have fresh : (z.1,b)∉({z} : Finset (X×F)) := by
            simpa only [mem_singleton] using fun e : (z.1,b)=z=>neq (congrArg Prod.snd e)
          simpa [Q,h] using flower_count r {z} (z.1,b) fresh (by simpa using hr)
        _ ≤ (p-1)*Q := by simp [p]
    have bound : ((level (V:=X×F) r).filter collision).card ≤ h*((p-1)*Q) := by
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      calc
        _ ≤ ∑ _z:X×F,(p-1)*Q := sum_le_sum fun z _ => fc z
        _ = _ := by simp [h]
    have scale : (p-1)*s ≤ h-1 := by
      rw [heq]
      have back : p=(p-1)+1 := by omega
      conv_rhs => rw [back]
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p-1) s]
      omega
    have pair := choose_pair h r hh hr
    calc
      _ ≤ (h*((p-1)*Q))*s := Nat.mul_le_mul_right _ bound
      _ = (h*Q)*((p-1)*s) := by ring
      _ ≤ (h*Q)*(h-1) := Nat.mul_le_mul_left _ scale
      _ = h.choose r*r*(r-1) := (by dsimp [Q];nlinarith only [pair])
      _ ≤ h.choose r*r*r := Nat.mul_le_mul_left _ (Nat.sub_le ..)
      _ = _ := by simp only [level,card_powersetCard,card_univ]; dsimp [h]; ring
  · have empty : ((level (V:=X×F) r).filter collision) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨lev,⟨x,hx,y,hy,_,ne⟩⟩ := mem_filter.mp he
      have eq := (mem_powersetCard.mp lev).2
      have := one_lt_card.mpr ⟨x,hx,y,hy,ne⟩
      omega
    simp [empty]

noncomputable def transverseHit (K : Finset (Finset (X×F))) (r : ℕ) :=
  (blocked K r).filter (fun e=>¬collision e)

/-- The denominator can safely be taken as the entire r-layer. -/
theorem transverse_good (K : Finset (Finset (X×F))) (r : ℕ)
    (size : ∀ P∈K,P.card≤r) (rpos : 0<r) (room : r < Fintype.card (X×F))
    (hs : 2≤Fintype.card X) (hp : 1≤Fintype.card F)
    (large : 48*(r+1)*r^2 ≤ Fintype.card X)
    (good : (level (V:=X×F) (r+1)).card ≤ 24*(blocked K (r+1)).card) :
    (level (V:=X×F) r).card ≤ 48*(r+1)*(transverseHit K r).card := by
  classical
  have lift := lift_fraction K r size room good
  have cc := collision_count (F:=F) r hs hp
  have both := card_filter_add_card_filter_not (s:=blocked K r) collision
  have ct : ((blocked K r).filter collision).card ≤ ((level (V:=X×F) r).filter collision).card :=
    card_le_card (filter_subset_filter _ (filter_subset ..))
  change ((blocked K r).filter collision).card + (transverseHit K r).card = (blocked K r).card at both
  have rp : 0<r^2 := by positivity
  have col : (48*(r+1)*((blocked K r).filter collision).card)*r^2
          ≤ (level (V:=X×F) r).card*r^2 := by
    nlinarith only [Nat.mul_le_mul_left ((blocked K r).filter collision).card large,
      Nat.mul_le_mul_right (Fintype.card X) ct,cc]
  have col' := Nat.le_of_mul_le_mul_right col rp
  rw [←both] at lift
  nlinarith only [lift,col']
#print axioms transverse_good
end ExplicitCNF.Signed
