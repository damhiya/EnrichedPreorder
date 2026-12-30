Declare Scope ordinary_proset_scope.
Delimit Scope ordinary_proset_scope with op.

Declare Scope enriched_proset_scope.
Delimit Scope enriched_proset_scope with ep.

Reserved Notation "x ⊑ y" (at level 70, no associativity).
Reserved Notation "(⊑)" (at level 0).
Reserved Notation "x ⊑{ A } y" (at level 70, no associativity).
Reserved Notation "(⊑{ A } )" (at level 0).

Reserved Notation "x ≡ y" (at level 70, no associativity).
Reserved Notation "(≡)" (at level 0).
Reserved Notation "x ≡{ A } y" (at level 70, no associativity).
Reserved Notation "(≡{ A } )" (at level 0).

Reserved Notation "x ⊗{ M } y" (at level 65, no associativity, format "x  ⊗{ M }  y").
Reserved Notation "I{ M }" (at level 0, format "I{ M }").

Reserved Notation "u ⋔{ P } x"
  (at level 65, no associativity, format "u  ⋔{ P }  x").
Reserved Notation "u ⋅{ C } x"
  (at level 65, no associativity, format "u  ⋅{ C }  x").

Reserved Notation "x ⊓{ C } y"
  (at level 66, left associativity, format "x  ⊓{ C }  y").
Reserved Notation "⊤{ C }" (at level 0, format "⊤{ C }").

Reserved Notation "x ⊔{ C } y"
  (at level 67, left associativity, format "x  ⊔{ C }  y").
Reserved Notation "⊥{ C }" (at level 0, format "⊥{ C }").

Reserved Notation "⨅{ C } i , x"
  (at level 10, i binder, x at level 200, format "⨅{ C }  i ,  x").

Reserved Notation "⨆{ C } i , x"
  (at level 10, i binder, x at level 200, format "⨆{ C }  i ,  x").

Reserved Notation "⨅{ C } i , w ⋔ x"
  (at level 10, i binder, w at level 200, x at level 200,
   format "⨅{ C }  i ,  w  ⋔  x").

Reserved Notation "⨆{ C } i , w ⋅ x"
  (at level 10, i binder, w at level 200, x at level 200,
   format "⨆{ C }  i ,  w  ⋅  x").

Reserved Notation "⨅ℓ{ C } i , x"
  (at level 10, i binder, x at level 200, format "⨅ℓ{ C }  i ,  x").

Reserved Notation "⨆ℓ{ C } i , x"
  (at level 10, i binder, x at level 200, format "⨆ℓ{ C }  i ,  x").

Reserved Notation "⨅ℓ{ C } i , w ⋔ x"
  (at level 10, i binder, w at level 200, x at level 200,
   format "⨅ℓ{ C }  i ,  w  ⋔  x").

Reserved Notation "⨆ℓ{ C } i , w ⋅ x"
  (at level 10, i binder, w at level 200, x at level 200,
   format "⨆ℓ{ C }  i ,  w  ⋅  x").

Reserved Notation "[ x , y ]{ M }" (at level 0, no associativity, format "[  x ,  y  ]{ M }").
