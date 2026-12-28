import Std
/-
Four-point cup/cap relations admit a common endpoint order.
Standalone proof for Lean 4.24 using Std. Main theorem: Alt.endpoint_order.
The only input assumption Four is at most one change of sign on every quadruple.
The intermediate index range [l,h] describes x l, y l, x (l+1), ..., x h, y h.
AllBox and AllStart are the two induction hypotheses. Integer coordinates here
are order labels, not the original Euclidean point coordinates.
-/

namespace Alt

abbrev Sign := Int → Int → Int → Bool
def Rise (a b c d : Bool) : Prop :=
  (a=true → b=true) ∧ (b=true → c=true) ∧ (c=true → d=true)
def Good (z : Sign) : Prop :=
  ∀ ⦃a b c d⦄, a<b → b<c → c<d →
    Rise (z a b c) (z a b d) (z a c d) (z b c d) ∨
    Rise (z b c d) (z a c d) (z a b d) (z a b c)
def E (z : Sign) (s : Bool) (a d : Int) : Prop :=
  ∃ p q, a<p ∧ p<q ∧ q<d ∧ z a p q=s ∧ z p q d=s

def rot (z : Sign) : Sign := fun a b c => !(z (-c) (-b) (-a))
variable {z : Sign} {s : Bool} {a b c d p q r t v x y : Int}

theorem Good.rotated (G : Good z) : Good (rot z) := by
  intro a b c d ab bc cd
  have := G (show -d < -c by omega) (show -c < -b by omega) (show -b < -a by omega)
  unfold Rise at this ⊢
  dsimp [rot]
  grind

@[simp] theorem rot_neg : rot z (-a) (-b) (-c) = !(z c b a) := by simp [rot]
@[simp] theorem rot_E : E (rot z) s (-a) (-b) ↔ E z (!s) b a := by
  constructor
  · rintro ⟨p,q,h,i,j,f,g⟩
    refine ⟨-q,-p,by omega,by omega,by omega,?_,?_⟩
    · simp [rot] at g; grind
    · simp [rot] at f; grind
  · rintro ⟨p,q,h,i,j,f,g⟩
    exact ⟨-q,-p,by omega,by omega,by omega,by simp [g],by simp [f]⟩

theorem Good.fill (G : Good z) (i : a<b) (j : b<c) (k : c<d)
    (f : z a b c=s) (g : z b c d=s) : z a b d=s ∧ z a c d=s := by
  have := G i j k
  unfold Rise at this
  cases s <;> grind

theorem Good.ad (G : Good z) (i : a<b) (j : b<c) (k : c<d)
    (f : z a b c=s) (g : z a c d=s) : z a b d=s := by
  have := G i j k
  unfold Rise at this
  cases s <;> grind

theorem Good.bc (G : Good z) (i : a<b) (j : b<c) (k : c<d)
    (f : z a b d=s) (g : z b c d=s) : z a c d=s := by
  have := G i j k
  unfold Rise at this
  cases s <;> grind

structure Span (z : Sign) (a p r d : Int) : Prop where
  cup : E z true a d
  fst : z a p d=true
  lst : z a r d=true
  left : ∀ ⦃x⦄, a<x → x≤r → z a x d=false → E z true x d
  right : ∀ ⦃y⦄, p≤y → y<d → z a y d=false → E z true a y

theorem replaceL (G : Good z) (ax : a<x) (xp : x<p) (pq : p<q) (qd : q<d)
    (f : z a p q=true) (g : z p q d=true) (h : z a x d=false) : z x p q=true := by
  have apd := (G.fill (show a<p by omega) pq qd f g).1
  cases i : z a x p with
  | true => have := G.ad ax xp (show p<d by omega) i apd; grind
  | false =>
    cases u : z x p q with
    | true => rfl
    | false => have := (G.fill ax xp pq i u).2; grind

theorem replaceR (G : Good z) (ap : a<p) (pq : p<q) (qy : q<y) (yd : y<d)
    (f : z a p q=true) (g : z p q d=true) (h : z a y d=false) : z p q y=true := by
  have aqd := (G.fill ap pq (show q<d by omega) f g).2
  cases i : z q y d with
  | true => have := G.bc (show a<q by omega) qy yd aqd i; grind
  | false =>
    cases u : z p q y with
    | true => rfl
    | false => have := (G.fill pq qy yd u i).1; grind

theorem rectangle (G : Good z) (ab : a<b) (_bc : b<c) (cd : c<d)
    (A : ¬E z false a c) (B : E z false b c) (C : ¬E z false b d) :
    Span z a c b d := by
  obtain ⟨p,q,bp,pq,qc,f,g⟩ := B
  have ap : a<p := by omega
  have qd : q<d := by omega
  have u : z a p q=true := by
    cases h : z a p q with
    | true => rfl
    | false => exact (A ⟨p,q,ap,pq,qc,h,g⟩).elim
  have w : z p q d=true := by
    cases h : z p q d with
    | true => rfl
    | false => exact (C ⟨p,q,bp,pq,qd,f,h⟩).elim
  obtain ⟨bpc,bqc⟩ := G.fill bp pq qc f g
  have l : z a b p=true := by
    cases h : z a b p with
    | true => rfl
    | false => exact (A ⟨b,p,ab,bp,by omega,h,bpc⟩).elim
  have k : z q c d=true := by
    cases h : z q c d with
    | true => rfl
    | false => exact (C ⟨q,c,by omega,qc,cd,bqc,h⟩).elim
  obtain ⟨apd,aqd⟩ := G.fill ap pq qd u w
  refine ⟨⟨p,q,ap,pq,qd,u,w⟩,G.bc (by omega) qc cd aqd k,
    G.ad ab bp (by omega) l apd,?_,?_⟩
  · intro x ax xb e
    exact ⟨p,q,by omega,pq,qd,replaceL G ax (by omega) pq qd u w e,w⟩
  · intro y cy yd e
    exact ⟨p,q,ap,pq,by omega,u,replaceR G ap pq (by omega) yd u w e⟩

end Alt

namespace Alt
variable {z : Sign} {a b c d p q r t v x y : Int}

theorem glue (G : Good z) (ab : a<b) (bc : b<c) (cd : c<d)
    (ap : a<p) (pc : p<c) (br : b<r) (rd : r<d)
    (A : Span z a p t c) (B : Span z b v r d)
    (i : z a b c=true) (j : z b c d=true) : Span z a p r d := by
  obtain ⟨abd,acd⟩ := G.fill ab bc cd i j
  refine ⟨⟨b,c,ab,bc,cd,i,j⟩,G.ad ap pc cd A.fst acd,G.bc ab br rd abd B.lst,?_,?_⟩
  · intro u au ur h
    by_cases ub : u<b
    · exact ⟨b,c,ub,bc,cd,replaceL G au ub bc cd i j h,j⟩
    have bu : b<u := by
      by_cases e : b=u
      · subst u; grind
      omega
    apply B.left bu ur
    cases k : z b u d with
    | false => rfl
    | true => have := G.bc ab bu (show u<d by omega) abd k; grind
  · intro u pu ud h
    by_cases cu : c<u
    · exact ⟨b,c,ab,bc,cu,i,replaceR G ab bc cu ud i j h⟩
    have uc : u<c := by
      by_cases e : u=c
      · subst u; grind
      omega
    apply A.right pu uc
    cases k : z a u c with
    | false => rfl
    | true => have := G.ad (show a<u by omega) uc cd k acd; grind

structure Back (z : Sign) (b x y c : Int) : Prop where
  cap : E z false b c
  fst : z b x c=false
  lst : z b y c=false
  left : ∀ ⦃t⦄, b<t → t≤x → z b t c=true → E z false t c
  right : ∀ ⦃t⦄, y≤t → t<c → z b t c=true → E z false b t

theorem Span.back (H : Span (rot z) (-c) (-x) (-y) (-b)) : Back z b x y c := by
  refine ⟨by simpa using H.cup,by simpa using H.fst,by simpa using H.lst,?_,?_⟩
  · intro u bu ux k
    simpa using H.right (y:=-u) (by omega) (by omega) (by simp [k])
  · intro u yu uc k
    simpa using H.left (x:=-u) (by omega) (by omega) (by simp [k])

theorem midL (G : Good z) (ab : a<b) (bt : b<t) (tc : t<c) (bx : b<x) (xc : x<c)
    (A : Span z a p t c) (M : Back z b x y c)
    (Q : ¬E z false t c) (R : ¬E z true x c) : z a b c=true := by
  cases h : z a b c with
  | true => rfl
  | false =>
    by_cases xt : x≤t
    · exact (R (A.left (by omega) xt (G.bc ab bx xc h M.fst))).elim
    cases k : z b t c with
    | true => exact (Q (M.left bt (by omega) k)).elim
    | false =>
      have f := G.bc ab bt tc h k
      rw [A.lst] at f
      contradiction

theorem midR (G : Good z) (bv : b<v) (vc : v<c) (by' : b<y) (yc : y<c) (cd : c<d)
    (B : Span z b v r d) (M : Back z b x y c)
    (Q : ¬E z false b v) (R : ¬E z true b y) : z b c d=true := by
  cases h : z b c d with
  | true => rfl
  | false =>
    by_cases vy : v≤y
    · exact (R (B.right vy (by omega) (G.ad by' yc cd M.lst h))).elim
    cases k : z b v c with
    | true => exact (Q (M.right (by omega) vc k)).elim
    | false =>
      have f := G.ad bv vc cd k h
      rw [B.fst] at f
      contradiction

theorem collide (A : Span z a p t c) (B : Back z a x d c)
    (pc : p<c) (dc : d<c) (fp : ¬E z false a p) (fd : ¬E z true a d) : False := by
  by_cases pd : p≤d
  · exact fd (A.right pd dc B.lst)
  · exact fp (B.right (by omega) pc A.fst)

end Alt

namespace Alt

abbrev Seq := Nat → Int
def rev (x : Seq) : Seq := fun i => -x i
def after (x : Seq) : Seq := fun i => -x (i+1)
def first (x : Seq) (l : Nat) (v : Int) : Seq := fun i => if i=l then v else x i
def last (x : Seq) (h : Nat) (v : Int) : Seq := fun i => if i=h then -v else -x (i+1)
def Low (x : Seq) (l h : Nat) := ∀ ⦃i⦄, l<i → i≤h → x l < x i
def High (y : Seq) (l h : Nat) := ∀ ⦃i⦄, l≤i → i<h → y i < y h

structure Frame (x y : Seq) (l h : Nat) : Prop where
  pos : ∀ ⦃i⦄, l≤i → i≤h → x i < y i
  neg : ∀ ⦃i⦄, l≤i → i<h → x (i+1) < y i
  xs : ∀ ⦃i j⦄, l≤i → i<j → j≤h → x i ≠ x j
  ys : ∀ ⦃i j⦄, l≤i → i<j → j≤h → y i ≠ y j

structure Loose (z : Sign) (x y : Seq) (l h : Nat) : Prop extends Frame x y l h where
  noD : ∀ ⦃i⦄, l≤i → i≤h → ¬E z false (x i) (y i)
  cup : ∀ ⦃i⦄, l<i → i<h → E z true (x i) (y i)
  cap : ∀ ⦃i⦄, l≤i → i<h → E z false (x (i+1)) (y i)
  noU : ∀ ⦃i⦄, l≤i → i<h → (l<i ∨ y (i+1)<y i) →
    (i+1<h ∨ x (i+1)<x i) → ¬E z true (x (i+1)) (y i)

structure Start (z : Sign) (x y : Seq) (l h : Nat) : Prop extends Frame x y l h where
  noD : ∀ ⦃i⦄, l≤i → i≤h → (i<h ∨ y (i-1)<y i ∨ i=l) → ¬E z false (x i) (y i)
  cup : ∀ ⦃i⦄, l<i → i≤h → E z true (x i) (y i)
  cap : ∀ ⦃i⦄, l≤i → i<h → E z false (x (i+1)) (y i)
  noU : ∀ ⦃i⦄, l≤i → i<h → ¬E z true (x (i+1)) (y i)

variable {z : Sign} {x y : Seq} {l h i j k : Nat} {v : Int}

theorem Frame.sub (F : Frame x y l h) (li : l≤i) (jh : j≤h) : Frame x y i j := by
  constructor
  · intro a b c; exact F.pos (by omega) (by omega)
  · intro a b c; exact F.neg (by omega) (by omega)
  · intro a b c d e; exact F.xs (by omega) d (by omega)
  · intro a b c d e; exact F.ys (by omega) d (by omega)

theorem Loose.sub (F : Loose z x y l h) (li : l≤i) (jh : j≤h) : Loose z x y i j := by
  refine ⟨F.toFrame.sub li jh,?_,?_,?_,?_⟩
  · intro a b c; exact F.noD (by omega) (by omega)
  · intro a b c; exact F.cup (by omega) (by omega)
  · intro a b c; exact F.cap (by omega) (by omega)
  · intro a b c d e
    apply F.noU (by omega) (by omega)
    · omega
    · omega

theorem Frame.dual (F : Frame x y l h) (li : l≤i) (jh : j<h) :
    Frame (rev y) (after x) i j := by
  constructor
  · intro a b c
    have := F.neg (i:=a) (by omega) (by omega)
    dsimp [rev,after]; omega
  · intro a b c
    have := F.pos (i:=a+1) (by omega) (by omega)
    dsimp [rev,after]; omega
  · intro a b c d e
    have := F.ys (i:=a) (j:=b) (by omega) d (by omega)
    dsimp [rev]; omega
  · intro a b c d e
    have := F.xs (i:=a+1) (j:=b+1) (by omega) (by omega) (by omega)
    dsimp [after]; omega

theorem Loose.middle (F : Loose z x y l h) (li : l<i) (jh : j+1<h) :
    Loose (rot z) (rev y) (after x) i j := by
  refine ⟨F.toFrame.dual (by omega) (by omega),?_,?_,?_,?_⟩
  · intro a b c
    simp only [rev,after,rot_E,Bool.not_false]
    exact F.noU (by omega) (by omega) (by omega) (by omega)
  · intro a b c
    simp only [rev,after,rot_E,Bool.not_true]
    exact F.cap (by omega) (by omega)
  · intro a b c
    simp only [rev,after,rot_E,Bool.not_false]
    exact F.cup (by omega) (by omega)
  · intro a b c _ _
    simp only [rev,after,rot_E,Bool.not_true]
    exact F.noD (by omega) (by omega)

theorem Start.pref (F : Start z x y l h) (ih : i≤h) (hi : High y l i) :
    Loose z x y l i := by
  refine ⟨F.toFrame.sub (Nat.le_refl _) ih,?_,?_,?_,?_⟩
  · intro a b c
    apply F.noD b (by omega)
    by_cases g : a=i
    · subst a
      by_cases e : l=i
      · omega
      exact Or.inr (Or.inl (hi (by omega) (by omega)))
    · omega
  · intro a b c; exact F.cup b (by omega)
  · intro a b c; exact F.cap b (by omega)
  · intro a b c _ _; exact F.noU b (by omega)

theorem Start.full (F : Start z x y l h) (hi : High y l h) : Loose z x y l h :=
  F.pref (Nat.le_refl _) hi

end Alt

namespace Alt
variable {z : Sign} {x y : Seq} {l h i j : Nat} {v : Int}

theorem Frame.fresh (F : Frame x y l h) (vl : v<y l)
    (sm : ∀ ⦃a⦄, l<a → a≤h → v<x a) : Frame (first x l v) y l h := by
  constructor
  · intro a la ah
    dsimp [first]; split
    · subst a; exact vl
    · exact F.pos la ah
  · intro a la ah
    dsimp [first]; rw [if_neg (by omega)]
    exact F.neg la ah
  · intro a b la ab bh
    dsimp [first]; rw [if_neg (show b≠l by omega)]
    split
    · exact Int.ne_of_lt (sm (by omega) bh)
    · exact F.xs la ab bh
  · exact F.ys

theorem Frame.tail (F : Frame x y l h) (li : l≤i) (jh : j≤h) (vj : v<y j)
    (ne : ∀ ⦃k⦄, i≤k → k<j → x (k+1) ≠ v) :
    Frame (rev y) (last x j v) i j := by
  constructor
  · intro a b c
    dsimp [rev,last]; split
    · subst a; omega
    · have := F.neg (i:=a) (by omega) (by omega)
      omega
  · intro a b c
    dsimp [rev,last]; rw [if_neg (by omega)]
    have := F.pos (i:=a+1) (by omega) (by omega)
    omega
  · intro a b c d e
    have := F.ys (i:=a) (j:=b) (by omega) d (by omega)
    dsimp [rev]; omega
  · intro a b c d e
    dsimp [last]; rw [if_neg (show a≠j by omega)]
    split
    · have := ne (k:=a) c (by omega)
      omega
    · have := F.xs (i:=a+1) (j:=b+1) (by omega) (by omega) (by omega)
      omega

theorem Start.close (F : Start z x y l h) (li : l≤i) (ih : i<h)
    (low : Low x l h) (miss : ¬E z true (x l) (y h)) :
    Loose (rot z) (rev y) (last x h (x l)) i h := by
  have en : x l < y h := by
    have := F.pos (i:=h) (by omega) (by omega)
    have := low (i:=h) (by omega) (by omega)
    omega
  have ne : ∀ ⦃k⦄, i≤k → k<h → x (k+1) ≠ x l := by
    intro k a b
    exact (F.xs (i:=l) (j:=k+1) (by omega) (by omega) (by omega)).symm
  refine ⟨F.toFrame.tail li (Nat.le_refl _) en ne,?_,?_,?_,?_⟩
  · intro a b c
    dsimp [rev,last]; split
    · subst a; simpa
    · simp only [rot_E,Bool.not_false]
      exact F.noU (by omega) (by omega)
  · intro a b c
    simp only [rev,last,if_neg (show a≠h by omega),rot_E,Bool.not_true]
    exact F.cap (by omega) c
  · intro a b c
    simp only [rev,last,if_neg (show a≠h by omega),rot_E,Bool.not_false]
    exact F.cup (by omega) (by omega)
  · intro a b c _ u
    simp only [rev,last,if_neg (show a≠h by omega),rot_E,Bool.not_true]
    apply F.noD (by omega) (by omega)
    dsimp [rev] at u
    rw [Nat.add_sub_cancel]; omega

theorem lastLow (li : l≤i) (low : Low x l h) :
    High (last x h (x l)) i h := by
  intro a b c
  have := low (i:=a+1) (by omega) (by omega)
  dsimp [last]; rw [if_neg (show a≠h by omega),if_pos rfl]
  omega

theorem Loose.firstMax (F : Loose z x y l h) (size : l+1<h)
    (high : ∀ ⦃i⦄, l<i → i<h → y i < y l) :
    Start (rot z) (rev y) (after x) l (h-1) := by
  refine ⟨F.toFrame.dual (by omega) (by omega),?_,?_,?_,?_⟩
  · intro a b c t
    simp only [rev,after,rot_E,Bool.not_false]
    apply F.noU b (by omega)
    · by_cases g : a=l
      · subst a; exact Or.inr (high (by omega) size)
      · omega
    · by_cases g : a=l
      · omega
      dsimp [after] at t
      rw [Nat.sub_add_cancel (by omega : 1≤a)] at t
      omega
  · intro a b c
    simp only [rev,after,rot_E,Bool.not_true]
    exact F.cap (by omega) (by omega)
  · intro a b c
    simp only [rev,after,rot_E,Bool.not_false]
    exact F.cup (by omega) (by omega)
  · intro a b c
    simp only [rev,after,rot_E,Bool.not_true]
    exact F.noD (by omega) (by omega)

end Alt

namespace Alt
def mirror (z : Sign) : Sign := fun a b c => z (-c) (-b) (-a)
def turn (l h : Nat) (x : Seq) : Seq := fun i => -x (h+l-i)
variable {z : Sign} {x y : Seq} {a b : Int} {s : Bool} {l h : Nat}

theorem Good.mirror (G : Good z) : Good (mirror z) := by
  intro a b c d i j k
  exact Or.symm (G (show -d < -c by omega) (show -c < -b by omega)
    (show -b < -a by omega))

@[simp] theorem mir_E : E (mirror z) s (-a) (-b) ↔ E z s b a := by
  constructor
  · rintro ⟨p,q,h,i,j,f,g⟩
    exact ⟨-q,-p,by omega,by omega,by omega,by simpa [mirror] using g,
      by simpa [mirror] using f⟩
  · rintro ⟨p,q,h,i,j,f,g⟩
    exact ⟨-q,-p,by omega,by omega,by omega,by simpa [mirror] using g,
      by simpa [mirror] using f⟩

@[simp] theorem turn0 : turn l h x l = -x h := by simp [turn]
@[simp] theorem turn1 : turn l h x h = -x l := by simp [turn]

theorem Loose.reverse (F : Loose z x y l h) :
    Loose (mirror z) (turn l h y) (turn l h x) l h := by
  have nxt : ∀ i, i<h → h+l-(i+1)+1=h+l-i := by intros; omega
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro i a b
    have := F.pos (i:=h+l-i) (by omega) (by omega)
    dsimp [turn]; omega
  · intro i a b
    have t := F.neg (i:=h+l-(i+1)) (by omega) (by omega)
    rw [nxt i b] at t
    dsimp [turn]; omega
  · intro i j a b c
    have t := F.ys (i:=h+l-j) (j:=h+l-i) (by omega) (by omega) (by omega)
    dsimp [turn]; omega
  · intro i j a b c
    have t := F.xs (i:=h+l-j) (j:=h+l-i) (by omega) (by omega) (by omega)
    dsimp [turn]; omega
  · intro i a b
    simp only [turn,mir_E]
    exact F.noD (by omega) (by omega)
  · intro i a b
    simp only [turn,mir_E]
    exact F.cup (by omega) (by omega)
  · intro i a b
    have t := F.cap (i:=h+l-(i+1)) (by omega) (by omega)
    rw [nxt i b] at t
    simpa only [turn,mir_E] using t
  · intro i a b c d
    dsimp [turn] at c d
    have t := F.noU (i:=h+l-(i+1)) (by omega) (by omega)
      (by rw [nxt i b]; omega) (by rw [nxt i b]; omega)
    rw [nxt i b] at t
    simpa only [turn,mir_E] using t

theorem highRev (H : High y l h) : Low (turn l h y) l h := by
  intro i a b
  have := H (i:=h+l-i) (by omega) (by omega)
  rw [turn0]; dsimp [turn]; omega

theorem lowRev (L : Low x l h) : High (turn l h x) l h := by
  intro i a b
  have := L (i:=h+l-i) (by omega) (by omega)
  rw [turn1]; dsimp [turn]; omega

end Alt

namespace Alt

def AllBox (n : Nat) := ∀ ⦃z : Sign⦄ ⦃x y : Seq⦄ ⦃l h : Nat⦄, Good z →
  l<h → h-l≤n → Loose z x y l h → Low x l h → High y l h →
  Span z (x l) (y l) (x h) (y h)

def AllStart (n : Nat) := ∀ ⦃z : Sign⦄ ⦃x y : Seq⦄ ⦃l h : Nat⦄, Good z →
  l<h → h-l≤n → Start z x y l h → Low x l h → E z true (x l) (y h)

variable {z : Sign} {x y : Seq} {l h i j n : Nat}

theorem idxMax (y : Seq) (lh : l≤h) :
    ∃ i, l≤i ∧ i≤h ∧ ∀ ⦃j⦄, l≤j → j≤h → y j ≤ y i := by
  induction h with
  | zero =>
    refine ⟨0,lh,by omega,?_⟩
    intro j a b; rw [show j=0 by omega]
    omega
  | succ h ih =>
    by_cases e : l=h+1
    · refine ⟨l,by omega,lh,?_⟩
      intro j a b; rw [show j=l by omega]; omega
    obtain ⟨i,a,b,c⟩ := ih (by omega)
    by_cases f : y (h+1) ≤ y i
    · refine ⟨i,a,by omega,?_⟩
      intro j u v
      by_cases w : j=h+1
      · rw [w]; exact f
      · exact c u (by omega)
    · refine ⟨h+1,lh,by omega,?_⟩
      intro j u v
      by_cases w : j=h+1
      · rw [w]; omega
      · have := c (j:=j) u (by omega)
        omega

theorem Frame.peak (F : Frame x y l h) (lh : l≤h) :
    ∃ i, l≤i ∧ i≤h ∧ High y l i ∧ Low (rev y) i h := by
  obtain ⟨i,a,b,c⟩ := idxMax y lh
  refine ⟨i,a,b,?_,?_⟩
  · intro j u v
    have := c (j:=j) u (by omega)
    have := F.ys u v b
    omega
  · intro j u v
    have := c (j:=j) (by omega) v
    have := F.ys a u v
    dsimp [rev]; omega

theorem Frame.pit (F : Frame x y l h) (lh : l≤h) :
    ∃ i, l≤i ∧ i≤h ∧ Low x i h ∧ ∀ ⦃k⦄, l≤k → k<i → x i < x k := by
  obtain ⟨i,a,b,c⟩ := idxMax (rev x) lh
  refine ⟨i,a,b,?_,?_⟩
  · intro j u v
    have t := c (j:=j) (by omega) v
    have := F.xs a u v
    dsimp [rev] at t; omega
  · intro j u v
    have t := c (j:=j) u (by omega)
    have := F.xs u v b
    dsimp [rev] at t; omega

theorem toStart (A : AllBox n) : AllStart n := by
  intro z x y l h G lh bound F L
  obtain ⟨i,li,ih,high,small⟩ := F.toFrame.peak (by omega)
  by_cases e : i=h
  · subst i; exact (A G lh bound (F.full high) L high).cup
  by_cases m : E z true (x l) (y h)
  · exact m
  have Q := (A G.rotated (by omega) (by omega) (F.close li (by omega) L m)
    small (lastLow li L))
  have q : Span (rot z) (-(y i)) (-(x (i+1))) (-(y h)) (-(x l)) := by
    simpa [rev,last,e] using Q
  have B := q.back
  have fp : ¬E z false (x l) (y l) := F.noD (by omega) (by omega) (by omega)
  by_cases j : l=i
  · subst i; exact (fp B.cap).elim
  have P := A G (by omega) (by omega) (F.pref ih high)
    (fun {_} u v => L u (by omega)) high
  have dc := small (i:=h) (by omega) (by omega)
  dsimp [rev] at dc
  exact (collide P B (high (by omega) (by omega)) (by omega) fp m).elim

theorem direct (G : Good z) (F : Loose z x y l h) (lh : l<h)
    (L : Low x l h) (H : High y l h)
    (cross : x h < y l) (cap : E z false (x h) (y l)) :
    Span z (x l) (y l) (x h) (y h) :=
  rectangle G (L lh (by omega)) cross (H (by omega) lh)
    (F.noD (by omega) (by omega)) cap (F.noD (by omega) (by omega))

theorem top (S : AllStart n) (G : Good z) (F : Loose z x y l h)
    (size : l+1<h) (bound : h-l≤n+1)
    (high : ∀ ⦃i⦄, l<i → i<h → y i < y l) :
    E z false (x h) (y l) := by
  have lo : Low (rev y) l (h-1) := by
    intro i u v
    have := high (i:=i) u (by omega)
    dsimp [rev]; omega
  have t := S G.rotated (by omega) (by omega) (F.firstMax size high) lo
  simpa only [rev,after,rot_E,Bool.not_true,Nat.sub_add_cancel (by omega : 1≤h)] using t

theorem bottom (S : AllStart n) (G : Good z) (F : Loose z x y l h)
    (size : l+1<h) (bound : h-l≤n+1)
    (low : ∀ ⦃i⦄, l<i → i<h → x h < x i) :
    E z false (x h) (y l) := by
  have high : ∀ ⦃i⦄, l<i → i<h → turn l h x i < turn l h x l := by
    intro i u v
    have := low (i:=h+l-i) (by omega) (by omega)
    rw [turn0]; dsimp [turn]; omega
  simpa only [turn0,turn1,mir_E] using top S G.mirror F.reverse size bound high

end Alt

namespace Alt

variable {z : Sign} {x y : Seq} {l h i j n : Nat}

theorem joinAt (A : AllBox n) (G : Good z) (F : Loose z x y l h)
    (bound : h-l≤n+1) (L : Low x l h) (H : High y l h)
    (li : l<i) (ih : i<h) (lo : Low x i h) (hi : High y l i) :
    Span z (x l) (y l) (x h) (y h) := by
  have u := A G li (by omega) (F.sub (by omega) (by omega))
    (fun {_} a b => L a (by omega)) hi
  have v := A G ih (by omega) (F.sub (by omega) (by omega))
    lo (fun {_} a b => H (by omega) b)
  exact glue G (L li (by omega)) (F.pos (by omega) (by omega)) (H (by omega) ih)
    (F.pos (by omega) (by omega)) (hi (by omega) li) (lo ih (by omega))
    (F.pos (by omega) (by omega)) u v u.lst v.fst

theorem around (A : AllBox n) (G : Good z) (F : Loose z x y l h)
    (bound : h-l≤n+1) (L : Low x l h) (H : High y l h)
    (li : l<i) (ij : i<j) (jh : j<h) (lo : Low x j h) (hi : High y l i)
    (inX : ∀ ⦃k⦄, i≤k → k<j → x j < x k)
    (inY : ∀ ⦃k⦄, i<k → k≤j → y k < y i) :
    Span z (x l) (y l) (x h) (y h) := by
  have u := A G li (by omega) (F.sub (by omega) (by omega))
    (fun {_} a b => L a (by omega)) hi
  have v := A G jh (by omega) (F.sub (by omega) (by omega))
    lo (fun {_} a b => H (by omega) b)
  have ab := L (i:=j) (by omega) (by omega)
  have cd := H (i:=i) (by omega) (by omega)
  have bt := inX (k:=i) (by omega) ij
  have vc := inY (k:=j) ij (by omega)
  have tc := F.pos (i:=i) (by omega) (by omega)
  have bv := F.pos (i:=j) (by omega) (by omega)
  apply glue G ab (by omega : x j<y i) cd
    (F.pos (by omega) (by omega)) (hi (by omega) li) (lo jh (by omega))
    (F.pos (by omega) (by omega)) u v
  all_goals
    by_cases e : i+1=j
    · have w : ¬E z true (x j) (y i) := by
        rw [← e]; exact F.noU (by omega) (by omega) (by omega) (by omega)
      first
      | cases t : z (x l) (x j) (y i) with
        | true => rfl
        | false => exact (w (u.left ab (by omega) t)).elim
      | cases t : z (x j) (y i) (y h) with
        | true => rfl
        | false => exact (w (v.right (by omega) cd t)).elim
    · have m := F.middle li (show j-1+1<h by omega)
      have sm : Low (rev y) i (j-1) := by
        intro k a b
        have := inY (k:=k) a (by omega)
        dsimp [rev]; omega
      have bg : High (after x) i (j-1) := by
        intro k a b
        have := inX (k:=k+1) (by omega) (by omega)
        dsimp [after]; rw [Nat.sub_add_cancel (by omega : 1≤j)]; omega
      have M := A G.rotated (by omega) (by omega) m sm bg
      simp only [rev,after,Nat.sub_add_cancel (by omega : 1≤j)] at M
      have jn : x j < y (j-1) := by
        simpa only [Nat.sub_add_cancel (by omega : 1≤j)] using F.neg (i:=j-1) (by omega) (by omega)
      first
      | exact midL G ab bt tc (inX (by omega) (by omega)) (F.neg (by omega) (by omega)) u M.back
          (F.noD (by omega) (by omega)) (F.noU (by omega) (by omega) (by omega) (by omega))
      | apply midR G bv vc jn
          (inY (by omega) (by omega)) cd v M.back (F.noD (by omega) (by omega))
        simpa only [Nat.sub_add_cancel (by omega : 1≤j)] using
          F.noU (i:=j-1) (by omega) (by omega) (by omega) (by omega)

end Alt

namespace Alt
variable {z : Sign} {x y : Seq} {l h i n : Nat}

theorem detour (S : AllStart n) (G : Good z) (F : Loose z x y l h)
    (bound : h-l≤n+1) (li : l<i) (ih : i+1<h)
    (ri : x h < y i)
    (sm : ∀ ⦃k⦄, i<k → k<h → x h < x k) : E z false (x h) (y i) := by
  by_cases D : E z false (x h) (y i)
  · exact D
  have g : Start z (first x i (x h)) y i (h-1) := by
    refine ⟨(F.toFrame.sub (by omega) (by omega)).fresh ri
      (by intro k a b; exact sm a (by omega)),?_,?_,?_,?_⟩
    · intro k a b _
      dsimp [first]; split
      · subst k; exact D
      · exact F.noD (by omega) (by omega)
    · intro k a b
      dsimp [first]; rw [if_neg (by omega)]
      exact F.cup (by omega) (by omega)
    · intro k a b
      dsimp [first]; rw [if_neg (by omega)]
      exact F.cap (by omega) (by omega)
    · intro k a b
      dsimp [first]; rw [if_neg (by omega)]
      exact F.noU (by omega) (by omega) (by omega) (by omega)
  have lo : Low (first x i (x h)) i (h-1) := by
    intro k a b
    dsimp [first]; rw [if_pos rfl,if_neg (by omega)]
    exact sm a (by omega)
  have U := S G (by omega) (by omega) g lo
  simp only [first,↓reduceIte] at U
  have end' := F.noU (i:=h-1) (by omega) (by omega) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 1≤h)]
        exact Or.inr (sm (by omega) (by omega)))
  rw [Nat.sub_add_cancel (by omega : 1≤h)] at end'
  exact (end' U).elim

theorem swing (S : AllStart n) (G : Good z) (F : Loose z x y l h)
    (bound : h-l≤n+1) (li : l<i) (ih : i+1<h)
    (br : x i < x h) (ri : x h < y i)
    (sm : ∀ ⦃k⦄, i<k → k<h → x h < x k)
    (bg : ∀ ⦃k⦄, l<k → k≤i → y k < y l) : E z false (x h) (y l) := by
  have D := detour S G F bound li ih ri sm
  have ne : ∀ ⦃k⦄, l≤k → k<i → x (k+1) ≠ x h := by
    intro k a b; exact F.xs (by omega) (by omega) (by omega)
  have g : Start (rot z) (rev y) (last x i (x h)) l i := by
    refine ⟨F.toFrame.tail (by omega) (by omega) ri ne,?_,?_,?_,?_⟩
    · intro k a b c
      by_cases e : k=i
      · subst k
        have q : ¬last x i (x h) (i-1) < last x i (x h) i := by
          dsimp [last]; rw [if_neg (by omega),if_pos rfl,Nat.sub_add_cancel (by omega : 1≤i)]
          omega
        exact False.elim (by omega)
      · simp only [rev,last,if_neg e,rot_E,Bool.not_false]
        apply F.noU (by omega) (by omega) _ (by omega)
        by_cases w : k=l
        · subst k; exact Or.inr (bg (by omega) (by omega))
        · omega
    · intro k a b
      by_cases e : k=i
      · subst k
        dsimp [rev,last]; rw [if_pos rfl]
        simpa only [rot_E,Bool.not_true]
      · simp only [rev,last,if_neg e,rot_E,Bool.not_true]
        exact F.cap (by omega) (by omega)
    · intro k a b
      simp only [rev,last,if_neg (show k≠i by omega),rot_E,Bool.not_false]
      exact F.cup (by omega) (by omega)
    · intro k a b
      simp only [rev,last,if_neg (show k≠i by omega),rot_E,Bool.not_true]
      exact F.noD (by omega) (by omega)
  have lo : Low (rev y) l i := by
    intro k a b
    have := bg a b
    dsimp [rev]; omega
  have u := S G.rotated li (by omega) g lo
  simpa [rev,last] using u

end Alt

namespace Alt
variable {z : Sign} {x y : Seq} {l h i j n : Nat}

theorem lastExists (p : Nat → Prop) (e : ∃ i, i<h ∧ p i) :
    ∃ i, i<h ∧ p i ∧ (∀ j, i<j → j<h → ¬p j) := by
  induction h with
  | zero => obtain ⟨_,h',_⟩ := e; omega
  | succ h ih =>
    by_cases t : p h
    · exact ⟨h,by omega,t,by intros; omega⟩
    obtain ⟨i,a,b⟩ := e
    have lt : i<h := by
      by_cases w : i=h
      · subst i; contradiction
      omega
    obtain ⟨j,c,d,f⟩ := ih ⟨i,lt,b⟩
    refine ⟨j,by omega,d,?_⟩
    intro k u v
    by_cases w : k=h
    · subst k; exact t
    exact f k u (by omega)

theorem E.lt {s : Bool} {a b : Int} (p : E z s a b) : a<b := by
  obtain ⟨_,_,_,_,_,_,_⟩ := p
  omega

theorem step (A : AllBox n) : AllBox (n+1) := by
  intro z x y l h G lh bound F L H
  have S := toStart A
  suffices (∃ i, l<i ∧ i<h ∧ Low x i h ∧ High y l i) ∨ E z false (x h) (y l) ∨
      Span z (x l) (y l) (x h) (y h) by
    rcases this with ⟨i,u,v,p,q⟩ | c | t
    · exact joinAt A G F bound L H u v p q
    · exact direct G F lh L H c.lt c
    · exact t
  by_cases e : h=l+1
  · right; left; rw [e]; exact F.cap (by omega) (by omega)
  have size : l+1<h := by omega
  by_cases ex : ∃ i, i<h ∧ l<i ∧ x i < x h
  case neg =>
    right; left; apply bottom S G F size bound
    intro i u v
    have ne := F.xs (i:=i) (j:=h) (by omega) v (by omega)
    have t : ¬x i<x h := fun r => ex ⟨i,v,u,r⟩
    omega
  obtain ⟨b,bh,⟨lb,br⟩,endb⟩ := lastExists _ ex
  have sm : ∀ ⦃k⦄, b<k → k<h → x h < x k := by
    intro k a c
    have ne := F.xs (i:=k) (j:=h) (by omega) c (by omega)
    have := endb k a c
    omega
  obtain ⟨i,li,ib,hi,bgy⟩ := (F.toFrame.sub (Nat.le_refl _) (show b≤h by omega)).peak (by omega)
  by_cases ie : i=l
  · subst i
    have bg : ∀ ⦃k⦄, l<k → k≤b → y k < y l := by
      intro k a c
      have t := bgy a c; dsimp [rev] at t; omega
    by_cases e' : b+1=h
    · right; left
      exact top S G F size bound (fun {_} a c => bg a (by omega))
    have ri : x h<y b := by
      have := F.neg (i:=b) (by omega) bh
      have := sm (k:=b+1) (by omega) (by omega)
      omega
    right; left
    exact swing S G F bound lb (by omega) br ri sm bg
  by_cases ib' : i=b
  · subst i
    left
    refine ⟨b,lb,bh,?_,hi⟩
    intro k a c
    by_cases ke : k=h
    · rw [ke]; exact br
    have := sm (k:=k) a (by omega)
    omega
  obtain ⟨j,ij,jh,lo,sg⟩ := (F.toFrame.sub (show l≤i+1 by omega)
    (Nat.le_refl _)).pit (by omega)
  have jb : j≤b := by
    by_cases gt : b<j
    · have t := sg (k:=b) (by omega) gt
      by_cases f : j=h
      · rw [f] at t; omega
      have := sm (k:=j) gt (by omega)
      omega
    omega
  have ne := F.xs (i:=i) (j:=j) li (by omega) jh
  by_cases tx : x i<x j
  · left
    refine ⟨i,by omega,by omega,?_,hi⟩
    intro k a c
    by_cases eq : k=j
    · rw [eq]; exact tx
    by_cases l' : k<j
    · have := sg (k:=k) a l'; omega
    have := lo (i:=k) (by omega) c; omega
  right; right
  apply around A G F bound L H (by omega) (by omega : i<j) (by omega) lo hi
  · intro k a c
    by_cases u : k=i
    · rw [u]; omega
    exact sg (by omega) c
  · intro k a c
    have t := bgy (i:=k) a (by omega)
    dsimp [rev] at t; omega

theorem allBox (n : Nat) : AllBox n := by
  induction n with
  | zero => intro z x y l h G lh bound; omega
  | succ _ ih => exact step ih

theorem allStart (n : Nat) : AllStart n := toStart (allBox n)

theorem noCycle (G : Good z) (F : Start z x y l h) (lh : l<h)
    (L : Low x l h) (close : ¬E z true (x l) (y h)) : False :=
  close (allStart (h-l) G lh (Nat.le_refl _) F L)

#print axioms noCycle
end Alt

namespace Alt
variable {z : Sign} {a b c d t : Int} {x y : Seq} {h n : Nat}
def Arc (z : Sign) (s : Bool) (a b : Int) := E z s a b ∧ ¬E z (!s) a b
def Link (z : Sign) (a b : Int) := ∃ c, Arc z true a c ∧ Arc z false b c
def Sorted (z : Sign) (a t : Int) (r : Int → Nat) :=
  ∀ ⦃x y⦄, a≤x → x<t → a≤y → y<t → Link z x y → r x < r y

structure Path (z : Sign) (a t : Int) (x y : Seq) (h : Nat) : Prop where
  bot : x 0 = a
  height : ∀ ⦃i⦄, 0<i → i≤h → a<x i ∧ x i<t
  arrow : ∀ ⦃i⦄, i<h → Arc z true (x i) (y i) ∧ Arc z false (x (i+1)) (y i)

def Reaches (z : Sign) (a t b : Int) := ∃ x y h, 0<h ∧ Path z a t x y h ∧ x h=b

theorem initial (ab : a<b) (bt : b<t) (k : Link z a b) : Reaches z a t b := by
  obtain ⟨c,p,q⟩ := k
  refine ⟨fun i => if i=0 then a else b,fun _ => c,1,by omega,⟨rfl,?_,?_⟩,rfl⟩
  · intro i u v
    rw [show i=1 by omega]; exact ⟨ab,bt⟩
  · intro i u
    rw [show i=0 by omega]; exact ⟨p,q⟩

theorem Reaches.go (p : Reaches z a t b) (ac : a<c) (ct : c<t) (k : Link z b c) :
    Reaches z a t c := by
  obtain ⟨x,y,h,hp,P,rfl⟩ := p
  obtain ⟨d,u,v⟩ := k
  refine ⟨first x (h+1) c,first y h d,h+1,by omega,⟨?_,?_,?_⟩,by simp [first]⟩
  · simpa [first] using P.bot
  · intro i m n
    dsimp [first]; split
    · exact ⟨ac,ct⟩
    · exact P.height m (by omega)
  · intro i m
    dsimp [first]
    by_cases e : i=h
    · subst i; simp [u,v]
    · rw [if_neg (by omega),if_neg e,if_neg (by omega)]
      exact P.arrow (by omega)

theorem Reaches.block (p : Reaches z a t b) (G : Good z)
    {r : Int → Nat} (old : Sorted z (a+1) t r) (bad : Link z b a) : False := by
  obtain ⟨x,y,h,hp,P,rfl⟩ := p
  obtain ⟨d,u,v⟩ := bad
  let f := first y h d
  have top : f h=d := if_pos rfl
  have pos : ∀ ⦃i⦄, i≤h → Arc z true (x i) (f i) := by
    intro i ih
    by_cases e : i=h
    · subst i; rw [top]; exact u
    · dsimp [f,first]; rw [if_neg e]; exact (P.arrow (by omega)).1
  have neg : ∀ ⦃i⦄, i<h → Arc z false (x (i+1)) (f i) := by
    intro i ih
    dsimp [f,first]; rw [if_neg (by omega)]; exact (P.arrow ih).2
  have inc : ∀ ⦃i j⦄, 0<i → i<j → j≤h → r (x i)<r (x j) := by
    intro i j pi ij jh
    induction j with
    | zero => omega
    | succ j ih =>
      obtain ⟨m,n⟩ := P.height (i:=j) (by omega) (by omega)
      obtain ⟨s,k⟩ := P.height (i:=j+1) (by omega) (by omega)
      have e := P.arrow (i:=j) (by omega)
      have w := old (by omega) n (by omega) k ⟨y j,e⟩
      by_cases e' : i=j
      · subst j; exact w
      · have := ih (by omega) (by omega); omega
  have L : Low x 0 h := by
    intro i j k
    rw [P.bot]; exact (P.height j k).1
  have Q : Frame x f 0 h := by
    constructor
    · intro i _ ih; exact (pos ih).1.lt
    · intro i _ ih; exact (neg ih).1.lt
    · intro i j _ ij jh eq
      by_cases e : i=0
      · subst i; have := L ij jh; omega
      have g := inc (i:=i) (by omega) ij jh
      rw [eq] at g; omega
    · intro i j _ ij jh eq
      obtain ⟨m,n⟩ := P.height (i:=j) (by omega) jh
      obtain ⟨s,k⟩ := P.height (i:=i+1) (by omega) (by omega)
      have q := neg (i:=i) (by omega)
      rw [eq] at q
      have w := old (by omega) n (by omega) k ⟨f j,pos jh,q⟩
      by_cases e : i+1=j
      · rw [e] at w; omega
      have := inc (i:=i+1) (by omega) (by omega) jh
      omega
  have W : Start z x f 0 h :=
    ⟨Q,fun {_} _ k _ => (pos k).2,fun {_} _ k => (pos k).1,
      fun {_} _ k => (neg k).1,fun {_} _ k => (neg k).2⟩
  exact noCycle G W hp L (by rw [P.bot,top]; exact v.2)

end Alt

namespace Alt
variable {z : Sign} {a t : Int}

theorem Link.diff {a b : Int} (f : Link z a b) : a≠b := by
  intro e; subst b
  obtain ⟨_,g,k⟩ := f
  exact g.2 k.1

theorem rowRank (G : Good z) (a t : Int) (n : Nat) (size : t-a≤n) :
    ∃ (r : Int → Nat) (B : Nat), (∀ x, r x<B) ∧ Sorted z a t r := by
  classical
  induction n generalizing a with
  | zero =>
    refine ⟨fun _ => 0,1,fun _ => Nat.zero_lt_succ _,?_⟩
    intro x y ax xt ay yt; omega
  | succ n ih =>
    obtain ⟨r,B,lt,old⟩ := ih (a+1) (by omega)
    let f (u : Int) := if u=a then B else if Reaches z a t u then B+1+r u else r u
    refine ⟨f,2*B+1,?_,?_⟩
    · intro u
      have := lt u
      dsimp [f]; split
      · omega
      · split <;> omega
    · intro x y ax xt ay yt link
      have xy := link.diff
      have rx := lt x
      have ry := lt y
      by_cases p : x=a
      · subst x
        have q := initial (by omega : a<y) yt link
        dsimp [f]; rw [if_pos rfl,if_neg (by omega),if_pos q]; omega
      by_cases q : y=a
      · subst y
        have m : ¬Reaches z a t x := fun h => h.block G old link
        dsimp [f]; rw [if_neg p,if_neg m,if_pos rfl]; omega
      have m := old (by omega) xt (by omega) yt link
      dsimp [f]; rw [if_neg p,if_neg q]
      by_cases u : Reaches z a t x
      · rw [if_pos u,if_pos (u.go (by omega) yt link)]; omega
      rw [if_neg u]; split <;> omega

theorem ranks (G : Good z) (n : Nat) :
    ∃ L R : Nat → Int, ∀ ⦃a b : Nat⦄, a<n → b<n →
      (Arc z true a b → L a<R b) ∧ (Arc z false a b → R b<L a) := by
  classical
  obtain ⟨r,B,_,old⟩ := rowRank G 0 n n (by omega)
  let val (b a : Nat) : Int := if a<n ∧ Arc z true a b then r a + (1:Int) else 0
  have sel : ∀ b, ∃ i, i≤n ∧ ∀ j, j≤n → val b j ≤ val b i := by
    intro b
    obtain ⟨i,_,hi,m⟩ := idxMax (val b) (show 0≤n by omega)
    exact ⟨i,hi,fun j jn => m (by omega) jn⟩
  let p b := Classical.choose (sel b)
  refine ⟨fun a => 2*(r a:Int)+1,fun b => 2*val b (p b),?_⟩
  intro a b an _
  dsimp only
  have m : val b a ≤ val b (p b) := (Classical.choose_spec (sel b)).2 a (by omega)
  constructor
  · intro u
    have w : val b a=r a + (1:Int) := if_pos ⟨an,u⟩
    omega
  · intro v
    by_cases u : p b<n ∧ Arc z true (p b) b
    · have w : val b (p b)=r (p b) + (1:Int) := if_pos u
      have pn := u.1
      have := old (x:=p b) (y:=a) (by omega) (by omega) (by omega) (by omega) ⟨b,u.2,v⟩
      omega
    · have w : val b (p b)=0 := if_neg u
      omega

end Alt


namespace Alt
abbrev Table := Nat → Nat → Nat → Bool

def Four (z : Table) (n : Nat) : Prop :=
  ∀ ⦃a b c d⦄, a<b → b<c → c<d → d<n →
    Rise (z a b c) (z a b d) (z a c d) (z b c d) ∨
    Rise (z b c d) (z a c d) (z a b d) (z a b c)
def Chain (z : Table) (s : Bool) (a d : Nat) :=
  ∃ b c, a<b ∧ b<c ∧ c<d ∧ z a b c=s ∧ z b c d=s

def extend (z : Table) (n : Nat) : Sign :=
  fun a b c => if a<0 then true else if c<n then z a.toNat b.toNat c.toNat else false

variable {z : Table} {n a b : Nat} {s : Bool}

theorem valid (F : Four z n) : Good (extend z n) := by
  intro a b c d ab bc cd
  by_cases u : a<0
  · right
    simp [Rise,extend,u]
  by_cases v : d<(n:Int)
  · simpa only [extend,if_neg u,if_neg (show ¬b<0 by omega),if_pos v,
      if_pos (show c<(n:Int) by omega)] using
      (F (a:=a.toNat) (b:=b.toNat) (c:=c.toNat) (d:=d.toNat)
        (by omega) (by omega) (by omega) (by omega))
  · right
    simp [Rise,extend,u,v,show ¬b<0 by omega]

theorem edge_iff (bn : b<n) : E (extend z n) s a b ↔ Chain z s a b := by
  constructor
  · rintro ⟨p,q,i,j,k,f,g⟩
    refine ⟨p.toNat,q.toNat,by omega,by omega,by omega,?_,?_⟩
    · simpa [extend,show q<(n:Int) by omega] using f
    · simpa [extend,show ¬p<0 by omega,bn] using g
  · rintro ⟨p,q,i,j,k,f,g⟩
    refine ⟨p,q,by omega,by omega,by omega,?_,?_⟩
    · simpa [extend,show q<n by omega] using f
    · simpa [extend,bn] using g

/-- One integer ranking of the two copies. Ties can be broken arbitrarily. -/
theorem endpoint_order (F : Four z n) :
    ∃ L R : Nat → Int, ∀ ⦃a b⦄, a<n → b<n →
      (Chain z true a b → ¬Chain z false a b → L a<R b) ∧
      (Chain z false a b → ¬Chain z true a b → R b<L a) := by
  obtain ⟨L,R,p⟩ := ranks (valid F) n
  refine ⟨L,R,?_⟩
  intro a b ha hb
  obtain ⟨i,j⟩ := p ha hb
  simp only [Arc,edge_iff hb,Bool.not_false,Bool.not_true] at i j
  exact ⟨fun u v => i ⟨u,v⟩,fun u v => j ⟨u,v⟩⟩

#print axioms endpoint_order
end Alt

