# Input lines hold a method, a column, an ID, a gap in percent of range and
# an exact rate. Average within each ID first, then give every ID one vote.
{
    key=$1 " " $2 " " $3
    if (!(key in rows)) {
        group[key]=$1 " " $2
        ids[$1 " " $2]++
        if (!($1 in seen)) { seen[$1]=1; name[++methods]=$1 }
    }
    rows[key]++; gap[key]+=$4; exact[key]+=$5
}
END {
    for (key in rows) { gaps[group[key]]+=gap[key]/rows[key]; hits[group[key]]+=exact[key]/rows[key] }
    count=split(columns, column, " ")
    for (i=1; i<=methods; i++) {
        line=name[i]
        for (c=1; c<=count; c++) {
            key=name[i] " " column[c]
            line=line sprintf(" %.4f/%.2f", gaps[key]/ids[key], hits[key]/ids[key])
        }
        print line
    }
}
