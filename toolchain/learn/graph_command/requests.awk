# Split the requests of refused.txt and published.txt into a directory for
# each: head has the package, the functions and the status, data.json the
# bytes of --inputs, and options and says are as they stand. order has the
# names in their order.
/^#/ { next }
{ word = $1; text = substr($0, length(word)+2) }
word == "request" {
    dir = out "/" $2
    system("mkdir \"" dir "\"")
    print text > (dir "/head"); close(dir "/head")
    order = order " " $2
    next
}
word == "inputs" {
    # <3*x> is x,x,x, from the inside to the outside.
    while (match(text, /<[0-9]+[*][^<>]*>/)) {
        one = substr(text, RSTART+1, RLENGTH-2)
        before = substr(text, 1, RSTART-1); after = substr(text, RSTART+RLENGTH)
        n = one; sub(/[*].*/, "", n); sub(/^[0-9]+[*]/, "", one)
        many = ""; left = n+0; power = one; first = 1
        while (left > 0) {
            if (left % 2) { many = first ? power : many "," power; first = 0 }
            left = int(left/2); if (left > 0) power = power "," power
        }
        text = before many after
    }
    printf "%s", text > (dir "/data.json"); close(dir "/data.json")
    next
}
{ print text > (dir "/" word); close(dir "/" word) }
END { print order > (out "/order") }
