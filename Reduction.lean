import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity


namespace Complement

/-- Trial division definition, independent of Mathlib. -/
def P (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Fin n, 2 ≤ d.val → n % d.val ≠ 0

instance (n : Nat) : Decidable (P n) := by unfold P; infer_instance

theorem prime_iff (n : Nat) :
    P n ↔ 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn, ?_⟩
    intro d hd
    have le := Nat.le_of_dvd (show 0 < n by omega) hd
    have pos := Nat.pos_of_dvd_of_pos hd (show 0 < n by omega)
    by_cases e : d = 1 ∨ d = n
    · exact e
    · exact False.elim (h ⟨d,by omega⟩ (by change 2 ≤ d; omega)
        (Nat.mod_eq_zero_of_dvd hd))
  · rintro ⟨hn,h⟩
    refine ⟨hn, ?_⟩
    intro d hd e
    have := h d.val (Nat.dvd_of_mod_eq_zero e)
    omega

def Sum0 (n : Nat) : Prop :=
  ∃ a b, (a = 0 ∨ P a) ∧ (b = 0 ∨ P b) ∧ a + b = n

def Exceptional (n : Nat) : Prop :=
  n = 1 ∨ (n % 2 = 1 ∧ 27 ≤ n ∧ ¬ P n ∧ ¬ P (n-2))

def Binary : Prop :=
  ∀ n : Nat, 4 ≤ n → n % 2 = 0 → ∃ a b, P a ∧ P b ∧ a+b=n

theorem parity {n} (h : P n) : n = 2 ∨ n % 2 = 1 := by
  have hn := h.1
  by_cases e : 2 < n
  · have k : n % 2 ≠ 0 := h.2 ⟨2,e⟩ (Nat.le_refl 2)
    omega
  · omega

theorem small : ∀ n : Fin 27, 3 ≤ n.val → n.val % 2 = 1 →
    P n.val ∨ P (n.val-2) := by decide

theorem excluded {n} (h : Exceptional n) : ¬ Sum0 n := by
  rintro ⟨a,b,ha,hb,hab⟩
  have aux : ∀ x y, (x = 0 ∨ P x) → (y = 0 ∨ P y) → x+y=n → False := by
    intro x y hx hy he
    unfold Exceptional at h
    rcases hx with rfl | px <;> rcases hy with rfl | py
    · omega
    · have := py.1
      have eq : y = n := by omega
      subst y
      rcases h with h | h
      · omega
      · exact h.2.2.1 py
    · have := px.1
      have eq : x = n := by omega
      subst x
      rcases h with h | h
      · omega
      · exact h.2.2.1 px
    · have ax := px.1
      have ay := py.1
      have bx := parity px
      have by' := parity py
      rcases h with h | h
      · omega
      · apply h.2.2.2
        rcases bx with e | e
        · rw [show n-2=y by omega]; exact py
        · rw [show n-2=x by omega]; exact px
  exact aux a b ha hb hab

theorem odd_case {n : Nat} (odd : n % 2 = 1) :
    (¬ Sum0 n) ↔ Exceptional n := by
  refine ⟨?_, excluded⟩
  intro miss
  by_cases one : n = 1
  · exact Or.inl one
  have np : ¬ P n := fun p => miss ⟨n,0,.inr p,.inl rfl,by omega⟩
  have nq : ¬ P (n-2) := fun p => miss ⟨2,n-2,.inr (by decide),.inr p,by omega⟩
  refine Or.inr ⟨odd,?_,np,nq⟩
  apply Nat.le_of_not_gt
  intro lt
  exact (small ⟨n,lt⟩ (show 3 ≤ n by omega) odd).elim np nq

theorem reduction : (∀ n, (¬ Sum0 n) ↔ Exceptional n) ↔ Binary := by
  constructor
  · intro h n hn even
    have s : Sum0 n := by
      apply Classical.byContradiction
      intro k
      have e := (h n).mp k
      unfold Exceptional at e
      omega
    have np : ¬ P n := fun p => by have := parity p; omega
    obtain ⟨a,b,ha,hb,e⟩ := s
    rcases ha with rfl | pa <;> rcases hb with rfl | pb
    · omega
    · exact False.elim (np ((show b=n by omega) ▸ pb))
    · exact False.elim (np ((show a=n by omega) ▸ pa))
    · exact ⟨a,b,pa,pb,e⟩
  · intro g n
    refine ⟨?_, excluded⟩
    intro miss
    have p2 : P 2 := by decide
    have nz : n ≠ 0 := fun e => miss ⟨0,0,.inl rfl,.inl rfl,by omega⟩
    have np : ¬ P n := fun p => miss ⟨n,0,.inr p,.inl rfl,by omega⟩
    have nt : n ≠ 2 := fun e => np (e.symm ▸ p2)
    by_cases one : n = 1
    · exact Or.inl one
    have odd : n % 2 = 1 := by
      apply Classical.byContradiction
      intro k
      obtain ⟨a,b,pa,pb,e⟩ := g n (by omega) (by omega)
      exact miss ⟨a,b,.inr pa,.inr pb,e⟩
    exact (odd_case odd).mp miss

#print axioms prime_iff
#print axioms odd_case
#print axioms reduction




private def witnesses : List Nat := [2,3,3,3,5,3,3,5,3,3,5,3,5,7,3,3,5,7,3,5,3,3,5,3,5,7,3,5,7,3,3,5,7,3,5,3,3,5,7,3,5,3,5,7,3,5,7,19,3,5,3,3,5,3,3,5,3,5,7,13,11,13,19,3,5,3,5,7,3,3,5,7,11,11,3,3,5,7,3,5,7,3,5,3,5,7,3,5,7,3,3,5,7,11,11,3,3,5,3,3,5,7,11,11,13,3,5,7,23,11,13,3,5,3,3,5,3,5,7,3,3,5,7,11,11,3,5,7,3,5,7,3,5,7,3,3,5,7,3,5,3,3,5,7,11,11,3,5,7,19,11,13,31,3,5,3,3,5,3,5,7,13,11,13,19,3,5,7,3,5,7,29,11,3,3,5,3,5,7,3,5,7,19,3,5,7,3,5,7,3,5,3,5,7,3,5,7,19,3,5,3,5,7,13,3,5,7,17,11,3,3,5,7,11,11,3,3,5,7,3,5,3,5,7,3,5,7,19,3,5,3,3,5,3,5,7,13,11,13,3,5,7,31,3,5,3,5,7,13]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem certificate : ∀ i : Fin 249,
    let n := 4 + 2*i.val
    let a := witnesses[i.val]?.getD 0
    P a ∧ P (n-a) ∧ a ≤ n := by decide +kernel

theorem finite_even (n : Nat) (lo : 4 ≤ n) (hi : n ≤ 500) (ev : n%2=0) :
    ∃ a b, P a ∧ P b ∧ a+b=n := by
  let i : Fin 249 := ⟨(n-4)/2, by omega⟩
  have eq : 4 + 2*i.val = n := by dsimp [i]; omega
  have h := certificate i
  dsimp only at h
  rw [eq] at h
  exact ⟨_, _, h.1, h.2.1, Nat.add_sub_of_le h.2.2⟩

theorem remaining : (∀ n, (¬ Sum0 n) ↔ Exceptional n) ↔
    ∀ n : Nat, 502 ≤ n → n%2=0 → ∃ a b, P a ∧ P b ∧ a+b=n := by
  rw [reduction]
  constructor
  · exact fun h n hn ev => h n (by omega) ev
  · intro h n hn ev
    by_cases le : n ≤ 500
    · exact finite_even n hn le ev
    · exact h n (by omega) ev

#print axioms remaining
/-- Descend from any nontrivial divisor to a least one. -/
private theorem leastDiv (m b : Nat) (hb : 2 ≤ b) (hd : b ∣ m) :
    ∃ d, 2 ≤ d ∧ d ∣ m ∧ ∀ e, 2 ≤ e → e ∣ m → d ≤ e := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases h : ∃ e, 2 ≤ e ∧ e ∣ m ∧ e < b
    · obtain ⟨e,he,hem,lt⟩ := h
      exact ih e lt he hem
    · refine ⟨b,hb,hd,?_⟩
      intro e he hem
      exact Nat.le_of_not_gt (fun lt => h ⟨e,he,hem,lt⟩)

/-- A composite has a prime divisor no larger than its square root. -/
theorem small_factor {m : Nat} (hm : 2 ≤ m) (bad : ¬ P m) :
    ∃ d, P d ∧ d*d ≤ m ∧ d ∣ m := by
  obtain ⟨d,hd,dm,least⟩ := leastDiv m m hm (Nat.dvd_refl m)
  have pd : P d := by
    refine (prime_iff d).mpr ⟨hd,?_⟩
    intro e ed
    have pos := Nat.pos_of_dvd_of_pos ed (show 0 < d by omega)
    have le := Nat.le_of_dvd (show 0 < d by omega) ed
    by_cases one : e = 1
    · exact Or.inl one
    · have := least e (by omega) (Nat.dvd_trans ed dm)
      omega
  refine ⟨d,pd,?_,dm⟩
  have ne : d ≠ m := fun eq => bad (eq ▸ pd)
  obtain ⟨k,eq⟩ := dm
  have hk : 2 ≤ k := by
    by_cases z : k = 0
    · simp [z] at eq; omega
    by_cases o : k = 1
    · simp [o] at eq; omega
    omega
  have le := least k hk ⟨d,eq.trans (Nat.mul_comm d k)⟩
  rw [eq]; exact Nat.mul_le_mul_left d le

def Clear (m : Nat) : Prop := ∀ d, P d → d*d ≤ m → ¬ d ∣ m

theorem clear_iff {m : Nat} (hm : 2 ≤ m) : Clear m ↔ P m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨d,p,sq,dv⟩ := small_factor hm bad
    exact h d p sq dv
  · intro p d q sq dv
    have hd := q.1
    have lt := Nat.mul_le_mul_left d hd
    have := (prime_iff m).mp p |>.2 d dv
    omega

/-- Test both summands, stopping each trial at its own square root.
    This preserves pairs where a summand itself is a small prime. -/
def Survivor (n : Nat) : Prop :=
  ∃ a, 3 ≤ a ∧ 2*a ≤ n ∧ a%2=1 ∧ Clear a ∧ Clear (n-a)

theorem sieve_iff {n : Nat} (hn : 6 ≤ n) (ev : n%2=0) :
    Survivor n ↔ ∃ a b, P a ∧ P b ∧ a+b=n := by
  constructor
  · rintro ⟨a,ha,le,_,p,q⟩
    exact ⟨a,n-a,(clear_iff (by omega)).mp p,(clear_iff (by omega)).mp q,by omega⟩
  · rintro ⟨a,b,p,q,e⟩
    have pa := parity p
    have pb := parity q
    have ha := p.1
    have hb := q.1
    have ca := (clear_iff ha).mpr p
    have cb := (clear_iff hb).mpr q
    by_cases le : a ≤ b
    · exact ⟨a,by omega,by omega,by omega,ca,by rwa [show n-a=b by omega]⟩
    · exact ⟨b,by omega,by omega,by omega,cb,by rwa [show n-b=a by omega]⟩

theorem sieve_reduction : (∀ n, (¬ Sum0 n) ↔ Exceptional n) ↔
    ∀ n : Nat, 502 ≤ n → n%2=0 → Survivor n := by
  rw [remaining]
  constructor
  · exact fun h n hn ev => (sieve_iff (by omega) ev).mpr (h n hn ev)
  · exact fun h n hn ev => (sieve_iff (by omega) ev).mp (h n hn ev)

/-- Any counterexample forces a covering by small prime divisors. -/
theorem cover {n : Nat} (bad : ¬ Survivor n) (a : Nat)
    (ha : 3 ≤ a) (le : 2*a ≤ n) (odd : a%2=1) :
    ∃ d, P d ∧ d*d ≤ n-3 ∧
      ((d*d ≤ a ∧ d ∣ a) ∨ (d*d ≤ n-a ∧ d ∣ n-a)) := by
  by_cases p : P a
  · have q : ¬ P (n-a) := fun q =>
      bad ⟨a,ha,le,odd,(clear_iff p.1).mpr p,(clear_iff q.1).mpr q⟩
    obtain ⟨d,pd,sq,dv⟩ := small_factor (by omega) q
    exact ⟨d,pd,by omega,.inr ⟨sq,dv⟩⟩
  · obtain ⟨d,pd,sq,dv⟩ := small_factor (by omega) p
    exact ⟨d,pd,by omega,.inl ⟨sq,dv⟩⟩

#print axioms sieve_reduction
#print axioms cover
/-- A prime split with distinct summands cannot use a divisor of the target. -/
theorem off_diagonal {n a b : Nat} (pa : P a) (pb : P b)
    (sum : a+b=n) (lt : a<b) : ¬ a ∣ n := by
  intro dv
  have ab : a ∣ b := (Nat.dvd_add_iff_right (Nat.dvd_refl a)).mpr (sum.symm ▸ dv)
  have := (prime_iff b).mp pb |>.2 a ab
  have := pa.1
  omega

/-- After removing the diagonal, only primes not dividing n can obstruct n-a. -/
def Pass (n a : Nat) : Prop :=
  P a ∧ 3 ≤ a ∧ 2*a < n ∧ ¬ a ∣ n ∧
    ∀ d, P d → d*d ≤ n-a → (¬ d ∣ n) → ¬ d ∣ n-a

theorem pass_sound {n a : Nat} (h : Pass n a) : P (n-a) := by
  obtain ⟨pa,lo,lt,an,test⟩ := h
  apply (clear_iff (by omega)).mp
  intro d pd sq dv
  apply test d pd sq _ dv
  intro dn
  have da : d ∣ a := by
    have k := Nat.dvd_sub dn dv
    rwa [show n-(n-a)=a by omega] at k
  have eq := (prime_iff a).mp pa |>.2 d da
  have := pd.1
  have e : d=a := by omega
  exact an (e ▸ dn)

theorem split_iff {n : Nat} (hn : 6 ≤ n) (ev : n%2=0) :
    Survivor n ↔ P (n/2) ∨ ∃ a, Pass n a := by
  constructor
  · rintro ⟨a,lo,le,_,ca,cb⟩
    have p := (clear_iff (by omega)).mp ca
    have q := (clear_iff (by omega)).mp cb
    by_cases eq : 2*a=n
    · left
      rwa [show n/2=a by omega]
    · right
      exact ⟨a,p,lo,by omega,off_diagonal p q (by omega) (by omega),
        fun d pd sq _ => cb d pd sq⟩
  · intro h
    apply (sieve_iff hn ev).mpr
    rcases h with p | ⟨a,ha⟩
    · exact ⟨n/2,n/2,p,p,by omega⟩
    · have := ha.2.2.1
      exact ⟨a,n-a,ha.1,pass_sound ha,by omega⟩

set_option maxRecDepth 5000
private theorem common_multiple (B : Nat) :
    ∃ m : Nat, 0 < m ∧ ∀ d, 1 ≤ d → d ≤ B → d ∣ m := by
  induction B with
  | zero => exact ⟨1,by decide,fun d lo hi => by omega⟩
  | succ b ih =>
    obtain ⟨m,pos,all⟩ := ih
    refine ⟨m*(b+1),Nat.mul_pos pos (by omega),?_⟩
    intro d lo hi
    by_cases e : d=b+1
    · subst d
      exact ⟨m,Nat.mul_comm _ _⟩
    · exact Nat.dvd_trans (all d lo (by omega)) (Nat.dvd_mul_right _ _)

/-- No fixed finite list of possible smaller summands can suffice.
    This does not assert that the constructed targets lack a prime split. -/
theorem bounded_search_fails (B lower : Nat) :
    ∃ n : Nat, lower < n ∧ 502 ≤ n ∧ n%2=0 ∧
      ∀ a b, P a → P b → a+b=n → B<a ∧ B<b := by
  obtain ⟨m,pos,all⟩ := common_multiple B
  let t := B+lower+502
  let n := m*(2*t)
  have big : 2*t ≤ n := by
    have k := Nat.mul_le_mul_right (2*t) (show 1 ≤ m by omega)
    simpa [n] using k
  have even : n%2=0 := Nat.mod_eq_zero_of_dvd
    ⟨m*t,by exact Nat.mul_left_comm m 2 t⟩
  have bound : ∀ a b, P a → P b → a+b=n → B<a := by
    intro a b pa pb e
    by_cases le : a ≤ B
    · have := pa.1
      have dv := Nat.dvd_trans (all a (by omega) le) (Nat.dvd_mul_right m (2*t))
      exact False.elim (off_diagonal pa pb e (by unfold t at big; omega) dv)
    · omega
  unfold t at big
  exact ⟨n,by omega,by omega,even,fun a b p q e =>
    ⟨bound a b p q e,bound b a q p (by omega)⟩⟩

theorem final_reduction : (∀ n, (¬ Sum0 n) ↔ Exceptional n) ↔
    ∀ n : Nat, 502 ≤ n → n%2=0 → ¬ P (n/2) → ∃ a, Pass n a := by
  rw [sieve_reduction]
  constructor
  · intro h n lo ev np
    exact ((split_iff (by omega) ev).mp (h n lo ev)).resolve_left np
  · intro h n lo ev
    apply (split_iff (by omega) ev).mpr
    by_cases p : P (n/2)
    · exact Or.inl p
    · exact Or.inr (h n lo ev p)

#print axioms bounded_search_fails
#print axioms final_reduction
/-- Euclid's construction, using only the trial-division predicate. -/
theorem larger_prime (B : Nat) : ∃ p, B < p ∧ P p := by
  obtain ⟨m,pos,all⟩ := common_multiple B
  have fac : ∃ p, P p ∧ p ∣ m+1 := by
    by_cases h : P (m+1)
    · exact ⟨_,h,Nat.dvd_refl _⟩
    · obtain ⟨p,hp,_,dv⟩ := small_factor (by omega) h
      exact ⟨p,hp,dv⟩
  obtain ⟨p,hp,dv⟩ := fac
  refine ⟨p,?_,hp⟩
  have := hp.1
  by_cases le : p ≤ B
  · have dm := all p (by omega) le
    have one := Nat.dvd_one.mp ((Nat.dvd_add_iff_right dm).mpr dv)
    omega
  · omega

/-- Unbounded even targets with two distinct, arbitrarily large summands. -/
theorem unbounded_splits (B : Nat) :
    ∃ n a b : Nat, 502 ≤ n ∧ n%2=0 ∧ B<a ∧ a<b ∧
      P a ∧ P b ∧ a+b=n ∧ Survivor n := by
  obtain ⟨a,ha,pa⟩ := larger_prime (B+502)
  obtain ⟨b,hb,pb⟩ := larger_prime a
  have oa := parity pa
  have ob := parity pb
  have ev : (a+b)%2=0 := by omega
  exact ⟨a+b,a,b,by omega,ev,by omega,hb,pa,pb,rfl,
    (sieve_iff (by omega) ev).mpr ⟨a,b,pa,pb,rfl⟩⟩

/-- A fixed trial-divisor cutoff can accept a composite complement even
    when the proposed smaller prime is 3 and does not divide the target. -/
theorem bounded_sieve_fails (B : Nat) :
    ∃ n : Nat, B<n ∧ 502 ≤ n ∧ n%2=0 ∧ P 3 ∧ ¬ 3 ∣ n ∧
      (∀ d, P d → d ≤ B → ¬ d ∣ n-3) ∧ ¬ P (n-3) := by
  obtain ⟨q,hq,pq⟩ := larger_prime (B+502)
  let b := q*q
  have big : q < b := by
    have k := Nat.mul_le_mul_left q (show 2 ≤ q by omega)
    unfold b
    omega
  have notp : ¬ P b := by
    intro p
    have := (prime_iff b).mp p |>.2 q (Nat.dvd_mul_right q q)
    omega
  have odd : b%2=1 := by
    have h := parity pq
    unfold b
    rw [Nat.mul_mod,show q%2=1 by omega]
  have nd : ∀ d, P d → d < q → ¬ d ∣ b := by
    intro d pd lt dv
    have hd := pd.1
    have cop : ∀ x, x ∣ d → x ∣ q → x=1 := by
      intro x xd xq
      have k := (prime_iff q).mp pq |>.2 x xq
      have := Nat.le_of_dvd (show 0 < d by omega) xd
      omega
    have g : Nat.gcd d q = 1 :=
      cop _ (Nat.gcd_dvd_left d q) (Nat.gcd_dvd_right d q)
    have dq : d ∣ q := by
      have k : d ∣ Nat.gcd d q * q := Nat.dvd_gcd_mul_iff_dvd_mul.mpr dv
      rw [g] at k
      simpa using k
    have := (prime_iff q).mp pq |>.2 d dq
    omega
  have p3 : P 3 := by decide
  refine ⟨3+b,by omega,by omega,by omega,p3,?_,?_,?_⟩
  · intro dv
    exact nd 3 p3 (by omega) ((Nat.dvd_add_iff_right (Nat.dvd_refl 3)).mpr dv)
  · rw [show 3+b-3=b by omega]
    exact fun d pd le => nd d pd (by omega)
  · rwa [show 3+b-3=b by omega]

#print axioms unbounded_splits
#print axioms bounded_sieve_fails
/-- Remove only prime divisors up to the cube root of the complement. -/
def Rough (m : Nat) : Prop := ∀ d, P d → d*d*d ≤ m → ¬ d ∣ m

def TwoFactors (m : Nat) : Prop :=
  ∃ d e, P d ∧ P e ∧ d ≤ e ∧ m=d*e

theorem prime_rough {m} (p : P m) : Rough m := by
  intro d pd cube dv
  have hd := pd.1
  have k := Nat.mul_le_mul_left (d*d) (show 1 ≤ d by omega)
  exact (clear_iff p.1).mpr p d pd (by simpa using Nat.le_trans k cube) dv

theorem two_not_prime {m} (h : TwoFactors m) : ¬ P m := by
  obtain ⟨d,e,p,q,_,rfl⟩ := h
  intro prime
  have hd := p.1
  have he := q.1
  have k := Nat.mul_le_mul_left d he
  have := (prime_iff _).mp prime |>.2 d (Nat.dvd_mul_right d e)
  omega

/-- Once all factors through the cube root have been removed, every
    composite survivor has exactly two prime factors, with multiplicity. -/
theorem rough_composite {m} (lo : 2 ≤ m) (r : Rough m) (np : ¬ P m) :
    TwoFactors m := by
  obtain ⟨d,p,sq,⟨k,eq⟩⟩ := small_factor lo np
  have hd := p.1
  have le : d ≤ k := Nat.le_of_mul_le_mul_left (eq ▸ sq) (by omega)
  refine ⟨d,k,p,?_,le,eq⟩
  apply Classical.byContradiction
  intro nk
  obtain ⟨e,q,ee,ek⟩ := small_factor (show 2 ≤ k by omega) nk
  by_cases ed : e ≤ d
  · apply r e q _ (Nat.dvd_trans ek ⟨d,eq.trans (Nat.mul_comm d k)⟩)
    rw [eq,Nat.mul_comm d k]
    exact Nat.mul_le_mul ee ed
  · apply r d p _ ⟨k,eq⟩
    rw [eq,Nat.mul_comm d k]
    have de : d ≤ e := by omega
    exact Nat.mul_le_mul_right d (Nat.le_trans (Nat.mul_le_mul de de) ee)

def Candidate (n a : Nat) : Prop :=
  3 ≤ a ∧ 2*a ≤ n ∧ P a

noncomputable def tally (s : List Nat) (f : Nat → Prop) : Nat := by
  classical
  exact s.countP (fun x => decide (f x))

theorem tally_pos (s : List Nat) (f : Nat → Prop) :
    0 < tally s f ↔ ∃ x, x ∈ s ∧ f x := by
  classical
  simp [tally,List.countP_pos_iff]

theorem tally_add (s : List Nat) (f g h : Nat → Prop)
    (part : ∀ x, f x ↔ g x ∨ h x) (disj : ∀ x, g x → ¬ h x) :
    tally s f = tally s g + tally s h := by
  classical
  induction s with
  | nil => simp [tally]
  | cons x xs ih =>
    have step (k : Nat → Prop) :
        tally (x::xs) k = tally xs k + (if k x then 1 else 0) := by
      simp [tally,List.countP_cons]
    rw [step,step,step,ih]
    by_cases gx : g x
    · simp [gx,disj x gx,part]; omega
    · by_cases hx : h x <;> simp [gx,hx,part]; omega

def pool (n : Nat) := List.range (n/2+1)

noncomputable def roughCount (n : Nat) :=
  tally (pool n) (fun a => Candidate n a ∧ Rough (n-a))

noncomputable def pairCount (n : Nat) :=
  tally (pool n) (fun a => Candidate n a ∧ P (n-a))

noncomputable def semiprimeCount (n : Nat) :=
  tally (pool n) (fun a => Candidate n a ∧ Rough (n-a) ∧ TwoFactors (n-a))

theorem exact_count (n : Nat) :
    roughCount n = pairCount n + semiprimeCount n := by
  apply tally_add
  · intro a
    constructor
    · rintro ⟨c,r⟩
      by_cases p : P (n-a)
      · exact Or.inl ⟨c,p⟩
      · have lo := c.1
        have le := c.2.1
        exact Or.inr ⟨c,r,rough_composite (by omega) r p⟩
    · rintro (⟨c,p⟩ | ⟨c,r,_⟩)
      · exact ⟨c,prime_rough p⟩
      · exact ⟨c,r⟩
  · rintro a ⟨_,p⟩ ⟨_,_,two⟩
    exact two_not_prime two p

theorem positive_iff (n : Nat) : 0 < pairCount n ↔ Survivor n := by
  unfold pairCount
  rw [tally_pos]
  constructor
  · rintro ⟨a,_,⟨lo,le,p⟩,q⟩
    have := parity p
    exact ⟨a,lo,le,by omega,(clear_iff p.1).mpr p,(clear_iff q.1).mpr q⟩
  · rintro ⟨a,lo,le,_,ca,cb⟩
    exact ⟨a,List.mem_range.mpr (by omega),
      ⟨lo,le,(clear_iff (by omega)).mp ca⟩,(clear_iff (by omega)).mp cb⟩

theorem counting_reduction : (∀ n, (¬ Sum0 n) ↔ Exceptional n) ↔
    ∀ n : Nat, 502 ≤ n → n%2=0 → semiprimeCount n < roughCount n := by
  rw [sieve_reduction]
  simp only [exact_count, ← positive_iff]
  constructor
  · intro h n lo ev
    have := h n lo ev
    omega
  · intro h n lo ev
    have := h n lo ev
    omega

#print axioms exact_count
#print axioms counting_reduction
end Complement










namespace Complement

/-- Prime candidates left after trial divisors through k. -/
def Live (n k a : Nat) : Prop :=
  P a ∧ 3 ≤ a ∧ 2*a < n ∧ ¬ a ∣ n ∧
    ∀ d, d ≤ k → P d → d*d ≤ n-a → (¬ d ∣ n) → ¬ d ∣ n-a

noncomputable def liveCount (n k : Nat) := tally (pool n) (Live n k)

theorem live_pass (n k : Nat) (cut : n < (k+1)*(k+1)) :
    0 < liveCount n k ↔ ∃ a, Pass n a := by
  unfold liveCount
  rw [tally_pos]
  constructor
  · rintro ⟨a,_,p,lo,lt,dv,h⟩
    refine ⟨a,p,lo,lt,dv,?_⟩
    intro d pd sq
    have le : d ≤ k := by
      by_cases e : k+1 ≤ d
      · have := Nat.mul_le_mul e e
        omega
      · omega
    exact h d le pd sq
  · rintro ⟨a,p,lo,lt,dv,h⟩
    exact ⟨a,List.mem_range.mpr (by omega),p,lo,lt,dv,fun d _ => h d⟩

/-- Only count newly removed candidates, avoiding repeated charges. -/
noncomputable def hits (n k : Nat) :=
  tally (pool n) (fun a => Live n k a ∧ ¬ Live n (k+1) a)

theorem split_stage (n k : Nat) :
    liveCount n k = liveCount n (k+1) + hits n k := by
  apply tally_add
  · intro a
    constructor
    · intro h
      by_cases e : Live n (k+1) a
      · exact Or.inl e
      · exact Or.inr ⟨h,e⟩
    · rintro (⟨p,l,t,d,h⟩ | ⟨h,_⟩)
      · exact ⟨p,l,t,d,fun x le => h x (by omega)⟩
      · exact h
  · exact fun _ h r => r.2 h

/-- For an active prime d, one of d-1 nonzero residue classes can be
    removed. The ratio is a reference value, never a uniformity assumption. -/
def active (n d : Nat) : Prop := 3 ≤ d ∧ P d ∧ d*d ≤ n ∧ ¬ d ∣ n

noncomputable def den (n d : Nat) : Nat := by
  classical
  exact if active n d then d-1 else 1

noncomputable def num (n d : Nat) : Nat := by
  classical
  exact if active n d then d-2 else 1

noncomputable def prodTo (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => f (k+1) * prodTo f k

/-- Integer-scaled accumulation of one-sided errors. -/
noncomputable def cost (n : Nat) (err : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => num n (k+1) * cost n err k + prodTo (den n) k * err (k+1)

def LocalBound (n k : Nat) (err : Nat → Nat) : Prop :=
  ∀ j, j < k →
    den n (j+1) * hits n j + num n (j+1) * liveCount n j ≤
    den n (j+1) * liveCount n j + err (j+1)

private theorem step_bound (A X Y D U V E F : Nat)
    (old : A ≤ D*X + E) (step : U*X ≤ V*Y + F) :
    U*A ≤ V*D*Y + (U*E + D*F) := by
  have h := Nat.mul_le_mul_left U old
  have t := Nat.mul_le_mul_left D step
  rw [Nat.mul_add] at h t
  rw [← Nat.mul_assoc U D X,Nat.mul_comm U D,Nat.mul_assoc D U X] at h
  rw [← Nat.mul_assoc D V Y,Nat.mul_comm D V] at t
  omega

theorem quantitative (n k : Nat) (err : Nat → Nat) (h : LocalBound n k err) :
    prodTo (num n) k * liveCount n 0 ≤
      prodTo (den n) k * liveCount n k + cost n err k := by
  induction k with
  | zero => simp [prodTo,cost]
  | succ k ih =>
    have old := ih (fun j lt => h j (by omega))
    have step := h k (by omega)
    have eq := congrArg (fun x => den n (k+1)*x) (split_stage n k)
    change den n (k+1) * liveCount n k = den n (k+1) * (liveCount n (k+1) + hits n k) at eq
    rw [Nat.mul_add] at eq
    rw [prodTo,prodTo,cost,Nat.mul_assoc (num n (k+1))]
    exact step_bound _ _ _ _ _ _ _ _ old (by omega)

theorem positive_from_errors (n k : Nat) (err : Nat → Nat)
    (cut : n < (k+1)*(k+1)) (h : LocalBound n k err)
    (margin : cost n err k < prodTo (num n) k * liveCount n 0) :
    ∃ a, Pass n a := by
  apply (live_pass n k cut).mp
  have q := quantitative n k err h
  by_cases z : liveCount n k = 0
  · rw [z,Nat.mul_zero] at q
    omega
  · omega

theorem sufficient (bounds : ∀ n : Nat, 502 ≤ n → n%2=0 → ¬ P (n/2) →
    ∃ k err, n < (k+1)*(k+1) ∧ LocalBound n k err ∧
      cost n err k < prodTo (num n) k * liveCount n 0) :
    ∀ n, (¬ Sum0 n) ↔ Exceptional n := by
  apply final_reduction.mpr
  intro n lo ev np
  obtain ⟨k,e,cut,h,m⟩ := bounds n lo ev np
  exact positive_from_errors n k e cut h m

#print axioms sufficient
/-- Exact characterization of the newly removed class. -/
theorem removed_iff {n j a : Nat} (ev : n%2=0) :
    (Live n j a ∧ ¬ Live n (j+1) a) ↔
    (Live n j a ∧ active n (j+1) ∧ (j+1)*(j+1) ≤ n-a ∧ (j+1) ∣ n-a) := by
  constructor
  · rintro ⟨h,bad⟩
    refine ⟨h,?_⟩
    apply Classical.byContradiction
    intro no
    apply bad
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
    intro d le p sq nd dv
    by_cases early : d ≤ j
    · exact h.2.2.2.2 d early p sq nd dv
    have eq : d=j+1 := by omega
    subst d
    have lo := p.1
    have ne : j+1 ≠ 2 := fun e => nd (e.symm ▸ Nat.dvd_of_mod_eq_zero ev)
    exact no ⟨⟨by omega,p,by omega,nd⟩,sq,dv⟩
  · rintro ⟨h,⟨_,p,_,nd⟩,sq,dv⟩
    exact ⟨h,fun later => later.2.2.2.2 _ (Nat.le_refl _) p sq nd dv⟩

noncomputable def classCount (n j : Nat) :=
  tally (pool n) (fun a => Live n j a ∧ (j+1)*(j+1) ≤ n-a ∧ (j+1) ∣ n-a)

/-- Positive part of the excess over a 1/j share, multiplied by j.
    Inactive stages cost zero. -/
noncomputable def excess (n d : Nat) : Nat := by
  classical
  exact if active n d then (d-1)*classCount n (d-1) - liveCount n (d-1) else 0

theorem excess_valid (n k : Nat) (ev : n%2=0) : LocalBound n k (excess n) := by
  classical
  intro j _
  by_cases act : active n (j+1)
  · have e : hits n j = classCount n j := by
      unfold hits classCount
      congr 1
      funext a
      exact propext (by rw [removed_iff ev]; simp [act])
    have lo := act.1
    have eq : j = (j+1-2)+1 := by omega
    have mul : j*liveCount n j = (j+1-2)*liveCount n j + liveCount n j := by
      exact (congrArg (fun x => x*liveCount n j) eq).trans (Nat.succ_mul _ _)
    simp only [den,num,excess,ite_eq_left act,Nat.add_sub_cancel,e]
    omega
  · have z : hits n j = 0 := by
      by_cases zero : hits n j = 0
      · exact zero
      obtain ⟨a,_,h⟩ := (tally_pos _ _).mp (show 0 < hits n j by omega)
      exact False.elim (act ((removed_iff ev).mp h).2.1)
    simp [den,num,excess,act,z]

theorem discrepancy_suffices
    (bound : ∀ n : Nat, 502 ≤ n → n%2=0 → ¬ P (n/2) →
      ∃ k, n < (k+1)*(k+1) ∧
        cost n (excess n) k < prodTo (num n) k * liveCount n 0) :
    ∀ n, (¬ Sum0 n) ↔ Exceptional n := by
  apply sufficient
  intro n lo ev np
  obtain ⟨k,cut,margin⟩ := bound n lo ev np
  exact ⟨k,excess n,cut,excess_valid n k ev,margin⟩

#print axioms discrepancy_suffices
end Complement





namespace Complement

theorem agrees (a : Nat) : P a ↔ a.Prime :=
  (prime_iff a).trans Nat.prime_def.symm

/-- The exact proposition in the official template, without asserting it. -/
def Target : Prop := ∀ n : ℕ,
  (¬ ∃ a b : ℕ, (a = 0 ∨ a.Prime) ∧ (b = 0 ∨ b.Prime) ∧ a + b = n) ↔
  (n = 1 ∨ (Odd n ∧ 27 ≤ n ∧ ¬ n.Prime ∧ ¬ (n - 2).Prime))

theorem bridge : Target ↔ (∀ n, (¬ Sum0 n) ↔ Exceptional n) := by
  simp only [Target, Sum0, Exceptional, agrees, Nat.odd_iff]

theorem exact_target : Target ↔
    ∀ n : Nat, 502 ≤ n → n%2=0 → semiprimeCount n < roughCount n :=
  bridge.trans counting_reduction

theorem conditional_target (bounds : ∀ n : Nat, 502 ≤ n → n%2=0 → ¬ P (n/2) →
    ∃ k err, n < (k+1)*(k+1) ∧ LocalBound n k err ∧
      cost n err k < prodTo (num n) k * liveCount n 0) : Target :=
  bridge.mpr (sufficient bounds)

#print axioms exact_target
#print axioms conditional_target

/-- Sufficient estimate for the exact frozen statement. The estimate
    remains an unproved hypothesis. -/
theorem frozen_of_discrepancy
    (bound : ∀ n : Nat, 502 ≤ n → n%2=0 → ¬ P (n/2) →
      ∃ k, n < (k+1)*(k+1) ∧
        cost n (excess n) k < prodTo (num n) k * liveCount n 0) :
    (by
    classical
    exact ∀ n : ℕ,
      (¬ ∃ a b : ℕ, (a = 0 ∨ a.Prime) ∧ (b = 0 ∨ b.Prime) ∧ a + b = n) ↔
      (n = 1 ∨ (Odd n ∧ 27 ≤ n ∧ ¬ n.Prime ∧ ¬ (n - 2).Prime))) :=
  bridge.mpr (discrepancy_suffices bound)

#print axioms frozen_of_discrepancy
end Complement




