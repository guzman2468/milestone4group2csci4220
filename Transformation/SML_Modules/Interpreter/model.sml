(* =========================================================================================================== *)
structure Model =

struct 

(* =========================================================================================================== *)
(* This function may be useful to get the leaf node of a tree -- which is always a string (even for integers).
   It is up to the interpreter to translate values accordingly (e.g., string to integer and string to boolean).
   
   Consult (i.e., open Int and open Bool) the SML structures Int and Bool for functions that can help with 
   this translation. 
*)
fun getLeaf( term ) = CONCRETE.leavesToStringRaw term 

(* For your typeChecker you may want to have a datatype that defines the types 
  (i.e., integer, boolean and error) in your language. *)
datatype types = INT | BOOL | ERROR;


(* It is recommended that your model store integers and Booleans in an internal form (i.e., as terms belonging to
   a userdefined datatype (e.g., denotable_value). If this is done, the store can be modeled as a list of such values.
*)
datatype denotable_value =  Boolean of bool 
                          | Integer of int;


type loc   = int
type env   = (string * types * loc) list
type store = (loc * denotable_value) list


(* The model defined here is a triple consisting of an environment, an address counter, and a store. The environment
   and the store are lists similar to what we have used in class. The address counter serves as an implementation of
   new(). Note that, depending on your implementation, this counter either contains the address of (1) the
   next available memory location, or (2) the last used memory location -- it all depends on when the counter is 
   incremented. *)
val initialModel = ( []:env, 0:loc, []:store )

(* here is where we would add accessEnv, accessStore, updateEnv, updateStore *)
(* getType, getLoc, as well as any other helper functions *)
 
(* return next available location in memory *)

fun new (_, counter:loc, _) = counter


(* adds a new id to the environment *)
fun updateEnv (id, idType, loc, (env:env, counter:loc, store:store)) =
    (
        (id, idType, loc)::env,
        counter + 1,
        store
    )


(* inserts or updates a value in the store *)
fun updateStore (loc, value, (env:env, counter:loc, store:store)) =
    let
        fun update [] = [(loc, value)]
          | update ((currentLoc, currentValue)::remaining) =
                if currentLoc = loc then
                    (loc, value)::remaining
                else
                    (currentLoc, currentValue)::update remaining
    in
        (env, counter, update store)
    end


(* get the type and loc of an id *)
fun accessEnv (id, (env:env, _:loc, _:store)) =
    let
        fun search [] =
                (* subject to change idk if this is entire correct for error handling *)
                raise Fail("Undeclared identifier: " ^ id)
          | search ((currentId, idType, loc)::remaining) =
                if currentId = id then
                    (idType, loc)
                else
                    search remaining
    in
        search env
    end


(* get the value stored at a specified loc *)
fun accessStore (loc, (_:env, _:loc, store:store)) =
    let
        fun search [] =
                (* subject to change idk if this is entire correct for error handling *)
                raise Fail("Uninitialized memory location")
          | search ((currentLoc, value)::remaining) =
                if currentLoc = loc then
                    value
                else
                    search remaining
    in
        search store
    end


fun getLoc (_:types, loc:loc) = loc

fun getType (idType:types, _:loc) = idType


(* =========================================================================================================== *)
end; (* struct *) 
(* =========================================================================================================== *)












